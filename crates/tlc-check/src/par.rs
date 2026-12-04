//! Parallel breadth-first exploration for `-workers N` (N > 1).
//!
//! Not a port of a Java file: Java's `Worker` threads share one state queue and one fingerprint set; here the evaluator is
//! `Rc`/`RefCell` based and cannot be shared, so every worker thread builds its own `Setup` (sharing the immutable `SpecObj`,
//! running semantic analysis + spec processing per thread) and the threads exchange only encoded states (`tlc_core::senc`) and
//! fingerprints.
//!
//! The search is level-synchronous: all workers expand the states of one level (claiming chunks of the level's states), insert
//! the fingerprints of the successors into a shared lock-free open-addressing `AtomicFpTable`, collect the new states of their
//! own into a private arena and meet at a barrier before the next level starts.  Therefore the totals (states generated, distinct
//! states, depth) are those of the sequential search; only the per-state out-degrees depend on which worker met a state first.
//!
//! The pass only ever *completes* an exploration.  Everything that needs Java's exact behaviour (an invariant violation, a
//! deadlock, any evaluation error, output of `Print`, `TLCSet` registers, a value that cannot be encoded, a panic ...) makes
//! [`explore`] return `None`; the sequential search (`bfs.rs`) then continues from the level where the parallel pass started and
//! produces the message and the trace exactly as `-workers 1` does.

use crate::bfs::{
    publish_ev_stats, state_check_invariants, state_check_invariants_from, state_fp, state_in_model, state_in_model_from,
    step_action_ok, step_check_implied_actions, CheckPlan, FpSet,
};
use std::cell::RefCell;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering::*};
use std::sync::{Arc, Barrier, Mutex, RwLock, RwLockReadGuard};
use tlc_core::actions::Mode;
use tlc_core::eval::{LabelBase, LabelSpec};
use tlc_core::flat::{FlatProg, FlatWord, MAX_FLAT_VARS};
use tlc_core::senc::{decode_state_pooled, encode_state_pooled, DomPool, WorkerDoms};
use tlc_core::spec::Setup;
use tlc_core::symmetry::{self, SymGroup};
use tlc_core::value::*;
use tlc_core::TlcOptions;

/// builds a fresh `Setup` (the evaluator state of one thread) for the specification being checked
pub type Factory<'a> = &'a (dyn Fn() -> Option<Setup> + Sync);

/// the stack of a worker thread (the same as the thread of the sequential search, see `tlc-cli`)
const WORKER_STACK: usize = 512 * 1024 * 1024;
const PROBE_LIMIT: usize = 1024;

/// encoded states, back to back
#[derive(Default)]
pub(crate) struct Arena {
    data: Vec<u8>,
    /// `offs[i]` = start of state `i` in `data` (it ends where state `i + 1` starts)
    offs: Vec<usize>,
}

impl Arena {
    /// appends the state `f` writes; `false` (nothing appended) if `f` fails
    pub(crate) fn push_with(&mut self, f: impl FnOnce(&mut Vec<u8>) -> bool) -> bool {
        let start = self.data.len();
        if f(&mut self.data) {
            self.offs.push(start);
            true
        } else {
            self.data.truncate(start);
            false
        }
    }
    pub(crate) fn push_state(&mut self, vals: &[Value]) -> bool {
        self.push_with(|d| tlc_core::senc::encode_state(vals, d))
    }
    pub(crate) fn push_state_pooled(&mut self, pool: &DomPool, doms: &mut WorkerDoms, vals: &[Value]) -> bool {
        self.push_with(|d| encode_state_pooled(pool, doms, vals, d))
    }
    fn len(&self) -> usize {
        self.offs.len()
    }
    fn get(&self, i: usize) -> &[u8] {
        let s = self.offs[i];
        let e = self.offs.get(i + 1).copied().unwrap_or(self.data.len());
        &self.data[s..e]
    }
}

/// the states of one level, in several arenas
struct Frontier {
    arenas: Vec<Arena>,
    /// `prefix[k]` = number of states in the arenas before arena `k` (one entry more than there are arenas)
    prefix: Vec<usize>,
}

impl Frontier {
    fn new(arenas: Vec<Arena>) -> Frontier {
        let mut prefix = Vec::with_capacity(arenas.len() + 1);
        let mut n = 0;
        for a in &arenas {
            prefix.push(n);
            n += a.len();
        }
        prefix.push(n);
        Frontier { arenas, prefix }
    }
    fn total(&self) -> usize {
        self.prefix[self.prefix.len() - 1]
    }
    fn get(&self, i: usize) -> &[u8] {
        let k = self.prefix.partition_point(|&p| p <= i) - 1;
        self.arenas[k].get(i - self.prefix[k])
    }
}

enum TryInsert {
    Inserted,
    Present,
    Full,
}

/// Lock-free open-addressing table of 64-bit fingerprints (0 is stored as 1); resizing is coordinated via `RwLock`.
struct AtomicFpTable {
    tab: Box<[AtomicU64]>,
    mask: usize,
    len: AtomicUsize,
    max_load: usize,
}

impl AtomicFpTable {
    fn with_capacity(cap: usize) -> Self {
        let cap = cap.max(16).next_power_of_two();
        let mut tab = Vec::with_capacity(cap);
        tab.resize_with(cap, || AtomicU64::new(0));
        AtomicFpTable { tab: tab.into_boxed_slice(), mask: cap - 1, len: AtomicUsize::new(0), max_load: cap / 2 }
    }

    fn from_seen(seen: &FpSet) -> Self {
        let raw = seen.raw_slots();
        if raw.len() >= (1 << 16) && raw.len().is_power_of_two() {
            let tab: Box<[AtomicU64]> = raw.iter().map(|&v| AtomicU64::new(v)).collect();
            let cap = tab.len();
            return AtomicFpTable { tab, mask: cap - 1, len: AtomicUsize::new(seen.len()), max_load: cap / 2 };
        }
        let t = Self::with_capacity((seen.len() * 2).max(1 << 16));
        for fp in seen.iter() {
            let _ = t.try_insert(fp);
        }
        t
    }

    #[inline]
    fn try_insert(&self, fp: u64) -> TryInsert {
        let fp = if fp == 0 { 1 } else { fp };
        if self.len.load(Relaxed) >= self.max_load {
            return TryInsert::Full;
        }
        let mut i = (fp as usize) & self.mask;
        for _ in 0..PROBE_LIMIT {
            let v = self.tab[i].load(Relaxed);
            if v == fp {
                return TryInsert::Present;
            }
            if v == 0 {
                match self.tab[i].compare_exchange(0, fp, Relaxed, Relaxed) {
                    Ok(_) => {
                        self.len.fetch_add(1, Relaxed);
                        return TryInsert::Inserted;
                    }
                    Err(cur) if cur == fp => return TryInsert::Present,
                    Err(_) => {}
                }
            }
            i = (i + 1) & self.mask;
        }
        TryInsert::Full
    }

    fn grow(&mut self) {
        let new_cap = self.tab.len() * 2;
        let mut new_tab: Vec<AtomicU64> = Vec::with_capacity(new_cap);
        new_tab.resize_with(new_cap, || AtomicU64::new(0));
        let new_mask = new_cap - 1;
        let mut new_len = 0usize;
        for slot in self.tab.iter_mut() {
            let fp = *slot.get_mut();
            if fp != 0 {
                let mut i = (fp as usize) & new_mask;
                while *new_tab[i].get_mut() != 0 {
                    i = (i + 1) & new_mask;
                }
                *new_tab[i].get_mut() = fp;
                new_len += 1;
            }
        }
        self.tab = new_tab.into_boxed_slice();
        self.mask = new_mask;
        self.len.store(new_len, Relaxed);
        self.max_load = new_cap / 2;
    }
}

pub(crate) struct Params<'a> {
    pub factory: Factory<'a>,
    pub opts: &'a TlcOptions,
    pub workers: usize,
    /// `-deadlock` is on and the specification asks for it
    pub check_deadlock: bool,
    pub nvars: usize,
    pub start: std::time::Instant,
    /// the states to expand (all of the same level, in queue order), their level
    pub frontier: Arena,
    pub level: u32,
    /// the fingerprints of every state seen so far
    pub seen: &'a FpSet,
    pub base_generated: u64,
    pub base_distinct: u64,
    pub base_max_level: u32,
}

pub(crate) struct Outcome {
    /// successors generated by the expanded states
    pub generated: u64,
    /// states found that were not known before
    pub new_distinct: u64,
    /// the deepest level that has a state
    pub max_level: u32,
    /// per expanded state: the number of successors it found first
    pub outdeg: Vec<u32>,
}

struct Shared<'a> {
    factory: Factory<'a>,
    opts: &'a TlcOptions,
    nworkers: usize,
    check_deadlock: bool,
    nvars: usize,
    start: std::time::Instant,
    fps: RwLock<AtomicFpTable>,
    grow_mu: Mutex<()>,
    need_grow: AtomicBool,
    frontier: Mutex<Arc<Frontier>>,
    /// next state of the frontier to hand out
    cursor: AtomicUsize,
    level: AtomicU32,
    max_level: AtomicU32,
    abort: AtomicBool,
    done: AtomicBool,
    /// the arenas the workers filled during the current level
    parts: Mutex<Vec<Arena>>,
    barrier: Barrier,
    generated: AtomicU64,
    distinct: AtomicU64,
    base_generated: u64,
    base_distinct: u64,
    dom_pool: DomPool,
}

impl Shared<'_> {
    fn grow_fps(&self, expected_cap: usize) {
        let _g = self.grow_mu.lock().unwrap();
        let mut w = self.fps.write().unwrap();
        if w.tab.len() == expected_cap {
            w.grow();
        }
        self.need_grow.store(false, Release);
    }

    /// true if the fingerprint was not yet present; drops/re-acquires `guard` only if the table needs to grow
    #[inline]
    fn insert_with_guard<'g>(&'g self, guard: &mut Option<RwLockReadGuard<'g, AtomicFpTable>>, fp: u64) -> bool {
        loop {
            if self.need_grow.load(Acquire) {
                drop(guard.take());
                drop(self.grow_mu.lock().unwrap());
                *guard = Some(self.fps.read().unwrap());
            }
            let g = guard.get_or_insert_with(|| self.fps.read().unwrap());
            let cap = g.tab.len();
            match g.try_insert(fp) {
                TryInsert::Inserted => return true,
                TryInsert::Present => return false,
                TryInsert::Full => {
                    self.need_grow.store(true, Release);
                    drop(guard.take());
                    self.grow_fps(cap);
                    *guard = Some(self.fps.read().unwrap());
                }
            }
        }
    }
}

/// what one worker thread owns
struct Ctx {
    setup: Setup,
    perms: SymGroup,
    plan: Option<CheckPlan>,
    next_label: Option<LabelSpec>,
}

struct Scratch {
    cur: Vec<Value>,
    buf: RefCell<Vec<Value>>,
    succs: Vec<Vec<Value>>,
    doms: WorkerDoms,
}

impl Scratch {
    fn new(nvars: usize) -> Self {
        Scratch { cur: Vec::with_capacity(nvars), buf: RefCell::new(vec![Value::Undef; nvars]), succs: Vec::new(), doms: WorkerDoms::new() }
    }
}

#[derive(Default)]
struct Local {
    generated: u64,
    new_distinct: u64,
    outdeg: Vec<u32>,
}

/// Explore everything reachable from `p.frontier`.  `None`: the pass did not complete (see the module comment).
pub(crate) fn explore(p: Params) -> Option<Outcome> {
    let n = p.workers.max(2);
    let sh = Shared {
        factory: p.factory,
        opts: p.opts,
        nworkers: n,
        check_deadlock: p.check_deadlock,
        nvars: p.nvars,
        start: p.start,
        fps: RwLock::new(AtomicFpTable::from_seen(p.seen)),
        grow_mu: Mutex::new(()),
        need_grow: AtomicBool::new(false),
        frontier: Mutex::new(Arc::new(Frontier::new(vec![p.frontier]))),
        cursor: AtomicUsize::new(0),
        level: AtomicU32::new(p.level),
        max_level: AtomicU32::new(p.base_max_level.max(p.level)),
        abort: AtomicBool::new(false),
        done: AtomicBool::new(false),
        parts: Mutex::new(Vec::new()),
        barrier: Barrier::new(n),
        generated: AtomicU64::new(0),
        distinct: AtomicU64::new(0),
        base_generated: p.base_generated,
        base_distinct: p.base_distinct,
        dom_pool: DomPool::new(),
    };
    let outs: Vec<Option<Vec<u32>>> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..n)
            .map(|_| {
                let sh = &sh;
                std::thread::Builder::new().stack_size(WORKER_STACK).spawn_scoped(s, move || worker_main(sh)).expect("spawn a search thread")
            })
            .collect();
        handles.into_iter().map(|h| h.join().ok()).collect()
    });
    if sh.abort.load(SeqCst) || outs.iter().any(|o| o.is_none()) {
        return None;
    }
    Some(Outcome {
        generated: sh.generated.load(SeqCst),
        new_distinct: sh.distinct.load(SeqCst),
        max_level: sh.max_level.load(SeqCst),
        outdeg: outs.into_iter().flatten().flatten().collect(),
    })
}

/// the evaluator state of one worker: a specification of its own, configured like the sequential search's
fn build_ctx(sh: &Shared) -> Option<Ctx> {
    let setup = (sh.factory)()?;
    publish_ev_stats(&setup, sh.opts);
    setup.ev.start_time.set(Some(sh.start));
    setup.ev.dep_memo_limit.set((131_072 / sh.nworkers).clamp(8192, 65_536));
    let perms = match &setup.symmetry {
        None => SymGroup::new(Vec::new()),
        Some(top) => {
            let v = setup.run_top(top, &setup.ev.empty(), &setup.ev.empty()).ok()?;
            if !v.is_set_like() {
                return None;
            }
            let (perms, _members) = symmetry::permutation_subgroup_members(&v).ok()?;
            SymGroup::new(perms)
        }
    };
    let plan = if sh.opts.continue_after_error { None } else { Some(CheckPlan::build(&setup)) };
    let next_label = setup.next.first().map(|nx| LabelSpec {
        base: Rc::new(LabelBase { name: Arc::from(nx.name.as_str()), params: vec![], pnames: vec![] }),
        stop: Rc::as_ptr(&nx.ex) as usize,
    });
    Some(Ctx { setup, perms, plan, next_label })
}

fn worker_main(sh: &Shared) -> Vec<u32> {
    let ctx = catch_unwind(AssertUnwindSafe(|| build_ctx(sh))).ok().flatten();
    if ctx.is_none() {
        sh.abort.store(true, SeqCst);
    }
    sh.barrier.wait();
    let mut loc = Local::default();
    let mut scratch = Scratch::new(sh.nvars);
    loop {
        let fr: Arc<Frontier> = sh.frontier.lock().unwrap().clone();
        let level = sh.level.load(SeqCst);
        let mut out = Arena::default();
        if let Some(ctx) = &ctx {
            if !sh.abort.load(SeqCst) {
                process_level(ctx, sh, &fr, level, &mut out, &mut loc, &mut scratch);
            }
        }
        sh.generated.fetch_add(std::mem::take(&mut loc.generated), SeqCst);
        sh.distinct.fetch_add(std::mem::take(&mut loc.new_distinct), SeqCst);
        sh.parts.lock().unwrap().push(out);
        if sh.barrier.wait().is_leader() {
            advance(sh);
        }
        sh.barrier.wait();
        if sh.done.load(SeqCst) {
            break;
        }
    }
    loc.outdeg
}

/// all workers are at the barrier: the arenas they filled are the next level
fn advance(sh: &Shared) {
    let parts = std::mem::take(&mut *sh.parts.lock().unwrap());
    let next = Frontier::new(parts);
    if sh.abort.load(SeqCst) || next.total() == 0 {
        sh.done.store(true, SeqCst);
        return;
    }
    let level = sh.level.load(SeqCst) + 1;
    sh.level.store(level, SeqCst);
    sh.max_level.store(level, SeqCst);
    sh.cursor.store(0, SeqCst);
    *sh.frontier.lock().unwrap() = Arc::new(next);
}

fn process_level(ctx: &Ctx, sh: &Shared, fr: &Frontier, level: u32, out: &mut Arena, loc: &mut Local, scratch: &mut Scratch) {
    let total = fr.total();
    let chunk = (total / (sh.nworkers * 8)).clamp(1, 128);
    let mut fp_guard = Some(sh.fps.read().unwrap());
    while !sh.abort.load(Relaxed) {
        let a = sh.cursor.fetch_add(chunk, Relaxed);
        if a >= total {
            break;
        }
        for i in a..(a + chunk).min(total) {
            if sh.abort.load(Relaxed) {
                break;
            }
            if sh.need_grow.load(Acquire) {
                drop(fp_guard.take());
                drop(sh.grow_mu.lock().unwrap());
                fp_guard = Some(sh.fps.read().unwrap());
            }
            let r = catch_unwind(AssertUnwindSafe(|| expand(ctx, sh, &mut fp_guard, fr.get(i), level, out, loc, scratch)));
            if !matches!(r, Ok(Some(()))) {
                sh.abort.store(true, SeqCst);
                break;
            }
        }
    }
    drop(fp_guard);
}

/// Expand one state like the loop of the sequential search does (`Checker::run`); `None` where that loop would report something.
#[allow(clippy::too_many_arguments)]
fn expand<'g>(
    ctx: &Ctx,
    sh: &'g Shared,
    fp_guard: &mut Option<RwLockReadGuard<'g, AtomicFpTable>>,
    enc: &[u8],
    level: u32,
    out: &mut Arena,
    loc: &mut Local,
    scratch: &mut Scratch,
) -> Option<()> {
    let setup = &ctx.setup;
    let ev = setup.ev.clone();
    if !decode_state_pooled(&sh.dom_pool, &mut scratch.doms, enc, sh.nvars, &mut scratch.cur) {
        return None;
    }
    ev.epoch.set(ev.epoch.get() + 1);
    ev.counters.set([
        level as i64,
        (sh.base_generated + sh.generated.load(Relaxed) + loc.generated) as i64,
        (sh.base_distinct + sh.distinct.load(Relaxed) + loc.new_distinct) as i64,
        0,
        sh.max_level.load(Relaxed) as i64,
        0,
    ]);
    let nx = setup.next.first()?;
    scratch.buf.borrow_mut().fill(Value::Undef);
    scratch.succs.clear();
    *ev.cur_label.borrow_mut() = ctx.next_label.clone();
    ev.splitting.set(false);
    let mut incomplete = false;
    let r = ev.with_frame(nx.nslots.get(), |ev| {
        ev.enum_action(&nx.ex, Mode::Next, &scratch.cur, &scratch.buf, &mut || {
            let st = scratch.buf.borrow().clone();
            if st.iter().any(|v| matches!(v, Value::Undef)) {
                incomplete = true;
                return Ok(());
            }
            scratch.succs.push(st);
            Ok(())
        })
    });
    if r.is_err() || incomplete {
        return None;
    }
    if scratch.succs.is_empty() && sh.check_deadlock {
        return None;
    }
    let mut unseen = 0u32;
    for st in scratch.succs.drain(..) {
        loc.generated += 1;
        let in_model = match &ctx.plan {
            Some(plan) => state_in_model_from(setup, plan, &st, &scratch.cur),
            None => state_in_model(setup, &st),
        };
        let ok = in_model.and_then(|m| if m { step_action_ok(setup, &scratch.cur, &st) } else { Ok(false) }).ok()?;
        // Java: a successor outside the model is not stored but its invariants are still checked
        if !ok && !setup.invariants.is_empty() {
            let inv_r = match &ctx.plan {
                Some(plan) => state_check_invariants_from(setup, plan, &st, &scratch.cur),
                None => state_check_invariants(setup, &st),
            };
            if !matches!(inv_r, Ok(None)) {
                return None;
            }
        }
        if ok {
            let fp = state_fp(setup, &ctx.perms, &st).ok()?;
            if sh.insert_with_guard(fp_guard, fp) {
                let inv_r = match &ctx.plan {
                    Some(plan) => state_check_invariants_from(setup, plan, &st, &scratch.cur),
                    None => state_check_invariants(setup, &st),
                };
                if !matches!(inv_r, Ok(None)) {
                    return None;
                }
                if !out.push_state_pooled(&sh.dom_pool, &mut scratch.doms, &st) {
                    return None;
                }
                unseen += 1;
                loc.new_distinct += 1;
            }
        }
        if !setup.implied_actions.is_empty() && !matches!(step_check_implied_actions(setup, &scratch.cur, &st), Ok(None)) {
            return None;
        }
    }
    loc.outdeg.push(unseen);
    // everything with a side effect the sequential search orders (output, warnings, `TLCSet` registers) is left to it
    if !ev.out.borrow().is_empty() || !ev.warnings.borrow().is_empty() || !ev.tlc_registers.borrow().is_empty() || !ev.named_regs.borrow().is_empty() {
        return None;
    }
    Some(())
}

// ---------------------------------------------------------------------------------------------- Flat parallel BFS

pub(crate) struct FlatParams<'a> {
    pub prog: &'a FlatProg,
    #[cfg(feature = "jit")]
    pub jit: Option<&'a tlc_core::jit::JitProg>,
    pub workers: usize,
    pub check_deadlock: bool,
    pub frontier_words: Vec<FlatWord>,
    pub frontier_fps: Vec<u64>,
    pub level: u32,
    pub seen: &'a FpSet,
    pub base_max_level: u32,
}

struct FlatFrontier {
    words: Vec<Vec<FlatWord>>,
    fps: Vec<Vec<u64>>,
    prefix: Vec<usize>,
    w: usize,
    nvars: usize,
}

impl FlatFrontier {
    fn new(parts: Vec<(Vec<FlatWord>, Vec<u64>)>, w: usize, nvars: usize) -> FlatFrontier {
        let mut words = Vec::with_capacity(parts.len());
        let mut fps = Vec::with_capacity(parts.len());
        let mut prefix = Vec::with_capacity(parts.len() + 1);
        let mut n = 0usize;
        for (pw, pf) in parts {
            prefix.push(n);
            n += pw.len() / w;
            words.push(pw);
            fps.push(pf);
        }
        prefix.push(n);
        FlatFrontier { words, fps, prefix, w, nvars }
    }

    fn total(&self) -> usize {
        self.prefix[self.prefix.len() - 1]
    }

    #[inline]
    fn get(&self, i: usize) -> (&[FlatWord], &[u64]) {
        let k = self.prefix.partition_point(|&p| p <= i) - 1;
        let idx = i - self.prefix[k];
        (
            &self.words[k][idx * self.w..(idx + 1) * self.w],
            &self.fps[k][idx * self.nvars..(idx + 1) * self.nvars],
        )
    }
}

struct FlatShared<'a> {
    prog: &'a FlatProg,
    #[cfg(feature = "jit")]
    jit: Option<&'a tlc_core::jit::JitProg>,
    nworkers: usize,
    check_deadlock: bool,
    fps: RwLock<AtomicFpTable>,
    grow_mu: Mutex<()>,
    need_grow: AtomicBool,
    frontier: Mutex<Arc<FlatFrontier>>,
    cursor: AtomicUsize,
    level: AtomicU32,
    max_level: AtomicU32,
    abort: AtomicBool,
    done: AtomicBool,
    parts: Mutex<Vec<(Vec<FlatWord>, Vec<u64>)>>,
    barrier: Barrier,
    generated: AtomicU64,
    distinct: AtomicU64,
}

impl FlatShared<'_> {
    fn grow_fps(&self, expected_cap: usize) {
        let _g = self.grow_mu.lock().unwrap();
        let mut w = self.fps.write().unwrap();
        if w.tab.len() == expected_cap {
            w.grow();
        }
        self.need_grow.store(false, Release);
    }

    #[inline]
    fn insert_with_guard<'g>(&'g self, guard: &mut Option<RwLockReadGuard<'g, AtomicFpTable>>, fp: u64) -> bool {
        loop {
            if self.need_grow.load(Acquire) {
                drop(guard.take());
                drop(self.grow_mu.lock().unwrap());
                *guard = Some(self.fps.read().unwrap());
            }
            let g = guard.get_or_insert_with(|| self.fps.read().unwrap());
            let cap = g.tab.len();
            match g.try_insert(fp) {
                TryInsert::Inserted => return true,
                TryInsert::Present => return false,
                TryInsert::Full => {
                    self.need_grow.store(true, Release);
                    drop(guard.take());
                    self.grow_fps(cap);
                    *guard = Some(self.fps.read().unwrap());
                }
            }
        }
    }
}

/// Explore all states reachable from `p.frontier_words` in parallel without per-worker SANY/Setup rebuilds.
pub(crate) fn explore_flat(p: FlatParams) -> Option<Outcome> {
    let n = p.workers.max(2);
    let w = p.prog.schema.total_words;
    let nvars = p.prog.schema.nvars;
    let sh = FlatShared {
        prog: p.prog,
        #[cfg(feature = "jit")]
        jit: p.jit,
        nworkers: n,
        check_deadlock: p.check_deadlock,
        fps: RwLock::new(AtomicFpTable::from_seen(p.seen)),
        grow_mu: Mutex::new(()),
        need_grow: AtomicBool::new(false),
        frontier: Mutex::new(Arc::new(FlatFrontier::new(vec![(p.frontier_words, p.frontier_fps)], w, nvars))),
        cursor: AtomicUsize::new(0),
        level: AtomicU32::new(p.level),
        max_level: AtomicU32::new(p.base_max_level.max(p.level)),
        abort: AtomicBool::new(false),
        done: AtomicBool::new(false),
        parts: Mutex::new(Vec::new()),
        barrier: Barrier::new(n),
        generated: AtomicU64::new(0),
        distinct: AtomicU64::new(0),
    };
    let outs: Vec<Option<Vec<u32>>> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..n)
            .map(|_| {
                let sh = &sh;
                std::thread::Builder::new().stack_size(WORKER_STACK).spawn_scoped(s, move || flat_worker_main(sh)).expect("spawn a flat search thread")
            })
            .collect();
        handles.into_iter().map(|h| h.join().ok()).collect()
    });
    if sh.abort.load(SeqCst) || outs.iter().any(|o| o.is_none()) {
        return None;
    }
    Some(Outcome {
        generated: sh.generated.load(SeqCst),
        new_distinct: sh.distinct.load(SeqCst),
        max_level: sh.max_level.load(SeqCst),
        outdeg: outs.into_iter().flatten().flatten().collect(),
    })
}

fn flat_worker_main(sh: &FlatShared) -> Vec<u32> {
    let w = sh.prog.schema.total_words;
    let nvars = sh.prog.schema.nvars;
    let mut loc = Local::default();
    let mut succ_words = Vec::with_capacity(w * 16);
    let mut succ_dirty = Vec::with_capacity(16);
    let mut succ_fps = [0u64; MAX_FLAT_VARS];
    loop {
        let fr: Arc<FlatFrontier> = sh.frontier.lock().unwrap().clone();
        let mut out_words = Vec::new();
        let mut out_fps = Vec::new();
        if !sh.abort.load(SeqCst) {
            flat_process_level(sh, &fr, &mut out_words, &mut out_fps, &mut loc, &mut succ_words, &mut succ_dirty, &mut succ_fps[..nvars]);
        }
        sh.generated.fetch_add(std::mem::take(&mut loc.generated), SeqCst);
        sh.distinct.fetch_add(std::mem::take(&mut loc.new_distinct), SeqCst);
        sh.parts.lock().unwrap().push((out_words, out_fps));
        if sh.barrier.wait().is_leader() {
            let parts = std::mem::take(&mut *sh.parts.lock().unwrap());
            let next = FlatFrontier::new(parts, w, nvars);
            if sh.abort.load(SeqCst) || next.total() == 0 {
                sh.done.store(true, SeqCst);
            } else {
                let level = sh.level.load(SeqCst) + 1;
                sh.level.store(level, SeqCst);
                sh.max_level.store(level, SeqCst);
                sh.cursor.store(0, SeqCst);
                *sh.frontier.lock().unwrap() = Arc::new(next);
            }
        }
        sh.barrier.wait();
        if sh.done.load(SeqCst) {
            break;
        }
    }
    loc.outdeg
}

#[allow(clippy::too_many_arguments)]
fn flat_process_level(
    sh: &FlatShared,
    fr: &FlatFrontier,
    out_words: &mut Vec<FlatWord>,
    out_fps: &mut Vec<u64>,
    loc: &mut Local,
    succ_words: &mut Vec<FlatWord>,
    succ_dirty: &mut Vec<u64>,
    succ_fps: &mut [u64],
) {
    let prog = sh.prog;
    let w = prog.schema.total_words;
    let total = fr.total();
    let chunk = (total / (sh.nworkers * 8)).clamp(1, 128);
    let mut fp_guard = Some(sh.fps.read().unwrap());
    while !sh.abort.load(Relaxed) {
        let a = sh.cursor.fetch_add(chunk, Relaxed);
        if a >= total {
            break;
        }
        for i in a..(a + chunk).min(total) {
            if sh.abort.load(Relaxed) {
                break;
            }
            if sh.need_grow.load(Acquire) {
                drop(fp_guard.take());
                drop(sh.grow_mu.lock().unwrap());
                fp_guard = Some(sh.fps.read().unwrap());
            }
            let (cur, cur_fps) = fr.get(i);
            succ_words.clear();
            succ_dirty.clear();
            #[cfg(feature = "jit")]
            let nsucc_res = match sh.jit {
                Some(j) => j.enum_next(prog, cur, succ_words, succ_dirty),
                None => prog.enum_next(cur, succ_words, succ_dirty),
            };
            #[cfg(not(feature = "jit"))]
            let nsucc_res = prog.enum_next(cur, succ_words, succ_dirty);
            let Ok(nsucc) = nsucc_res else {
                sh.abort.store(true, SeqCst);
                break;
            };
            if nsucc == 0 && sh.check_deadlock {
                sh.abort.store(true, SeqCst);
                break;
            }
            let mut unseen = 0u32;
            for k in 0..nsucc {
                let sw = &succ_words[k * w..(k + 1) * w];
                let dirty = succ_dirty[k];
                loc.generated += 1;
                #[cfg(feature = "jit")]
                let in_model_res = match sh.jit {
                    Some(j) => j.check_conjs(prog, &prog.constraints, false, sw, dirty),
                    None => prog.check_conjs(&prog.constraints, sw, dirty),
                };
                #[cfg(not(feature = "jit"))]
                let in_model_res = prog.check_conjs(&prog.constraints, sw, dirty);
                let Ok(in_model) = in_model_res else {
                    sh.abort.store(true, SeqCst);
                    break;
                };
                if !in_model {
                    #[cfg(feature = "jit")]
                    let inv_ok = match sh.jit {
                        Some(j) => matches!(j.check_conjs(prog, &prog.invariants, true, sw, dirty), Ok(true)),
                        None => matches!(prog.check_conjs(&prog.invariants, sw, dirty), Ok(true)),
                    };
                    #[cfg(not(feature = "jit"))]
                    let inv_ok = matches!(prog.check_conjs(&prog.invariants, sw, dirty), Ok(true));
                    if !prog.invariants.is_empty() && !inv_ok {
                        sh.abort.store(true, SeqCst);
                        break;
                    }
                    continue;
                }
                let fp = prog.schema.state_fp_incremental(sw, cur_fps, dirty, succ_fps);
                if sh.insert_with_guard(&mut fp_guard, fp) {
                    #[cfg(feature = "jit")]
                    let inv_ok = match sh.jit {
                        Some(j) => matches!(j.check_conjs(prog, &prog.invariants, true, sw, dirty), Ok(true)),
                        None => matches!(prog.check_conjs(&prog.invariants, sw, dirty), Ok(true)),
                    };
                    #[cfg(not(feature = "jit"))]
                    let inv_ok = matches!(prog.check_conjs(&prog.invariants, sw, dirty), Ok(true));
                    if !inv_ok {
                        sh.abort.store(true, SeqCst);
                        break;
                    }
                    out_words.extend_from_slice(sw);
                    out_fps.extend_from_slice(succ_fps);
                    unseen += 1;
                    loc.new_distinct += 1;
                }
            }
            if sh.abort.load(Relaxed) {
                break;
            }
            loc.outdeg.push(unseen);
        }
    }
    drop(fp_guard);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn atomic_fp_table_concurrent_inserts_and_grows() {
        let mut seen = FpSet::with_capacity(16);
        assert!(seen.insert(0));
        assert!(!seen.insert(1));
        for k in 2..5u64 {
            assert!(seen.insert(k));
        }
        let shared = Shared {
            factory: &|| None,
            opts: &TlcOptions::default(),
            nworkers: 8,
            check_deadlock: false,
            nvars: 0,
            start: std::time::Instant::now(),
            fps: RwLock::new(AtomicFpTable::from_seen(&seen)),
            grow_mu: Mutex::new(()),
            need_grow: AtomicBool::new(false),
            frontier: Mutex::new(Arc::new(Frontier::new(Vec::new()))),
            cursor: AtomicUsize::new(0),
            level: AtomicU32::new(0),
            max_level: AtomicU32::new(0),
            abort: AtomicBool::new(false),
            done: AtomicBool::new(false),
            parts: Mutex::new(Vec::new()),
            barrier: Barrier::new(8),
            generated: AtomicU64::new(0),
            distinct: AtomicU64::new(0),
            base_generated: 0,
            base_distinct: 0,
            dom_pool: DomPool::new(),
        };
        let total = 200_000u64;
        let inserted: usize = std::thread::scope(|s| {
            let handles: Vec<_> = (0..8)
                .map(|t| {
                    let sh = &shared;
                    s.spawn(move || {
                        let mut guard = Some(sh.fps.read().unwrap());
                        let mut count = 0usize;
                        for i in 0..total {
                            // overlapping + distinct keys across threads to exercise both races and grows
                            let fp = ((i.wrapping_mul(0x9E37_79B9_7F4A_7C15)) ^ ((t as u64) << 40)) % 150_000;
                            if sh.insert_with_guard(&mut guard, fp) {
                                count += 1;
                            }
                        }
                        count
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).sum()
        });
        let table = shared.fps.read().unwrap();
        // initial 5 keys (0..5, where 0 is stored as 1, so {1, 2, 3, 4} = 4 distinct keys? Wait: FpSet::insert maps 0 -> 1!)
        assert_eq!(inserted + 4, table.len.load(Relaxed));
        for k in [0u64, 1, 2, 3, 4] {
            assert!(matches!(table.try_insert(k), TryInsert::Present));
        }
    }
}
