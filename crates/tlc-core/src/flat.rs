//! Flat word/slot state layout and execution engine for static-domain TLA+ specifications.
//!
//! Track A of Issue #6 (pure Rust `std`, zero external dependencies):
//! * Represents scalar values (`Bool`, `Int`, `Str`, untyped `Model`) and small finite sets
//!   (`BitSet` up to 48 elements) as fixed-width 64-bit `FlatWord`s.
//! * Represents static-domain 1D/2D functions, sequences (`1..n`), and records as contiguous
//!   slices inside a flat state vector (`&[FlatWord]`).
//! * Computes fingerprints bit-for-bit identical to `Value::hash_into`, incrementally updating
//!   only variables marked in `dirty_mask`.
//! * Compiles `Next`, `CONSTRAINT`, and `INVARIANT` into `FlatProg` (`FAct` / `FExpr`), falling
//!   back cleanly to the general AST evaluator on any unsupported construct, dynamic domain,
//!   overflow, bounds error, or violation.

use crate::ir::*;
use crate::spec::Setup;
use crate::value::{model_type, str_fp_class, Hasher, Value};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use tla_sany::sem::{self, B};

// ---------------------------------------------------------------------------------------------- FlatWord

pub const TAG_SHIFT: u32 = 60;
pub const TAG_MASK: u64 = 0xFu64 << TAG_SHIFT;
pub const PAYLOAD_MASK: u64 = (1u64 << 32) - 1;
pub const BSET_BASE_SHIFT: u32 = 48;
pub const BSET_BASE_MASK: u64 = 0xFFFu64 << BSET_BASE_SHIFT;
pub const BSET_BITS_MASK: u64 = (1u64 << 48) - 1;

pub const TAG_UNDEF: u64 = 0;
pub const TAG_BOOL: u64 = 1;
pub const TAG_INT: u64 = 2;
pub const TAG_STR: u64 = 3;
pub const TAG_MODEL: u64 = 4;
pub const TAG_BSET: u64 = 5;

pub const MAX_BASE_ELEMS: usize = 48;
pub const MAX_FLAT_VARS: usize = 64;
pub const MAX_FLAT_WORDS: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub struct FlatWord(pub u64);

impl FlatWord {
    pub const UNDEF: FlatWord = FlatWord(0);

    #[inline(always)]
    pub const fn pack_bool(b: bool) -> FlatWord {
        FlatWord((TAG_BOOL << TAG_SHIFT) | (b as u64))
    }

    #[inline(always)]
    pub const fn pack_int(i: i32) -> FlatWord {
        FlatWord((TAG_INT << TAG_SHIFT) | (i as u32 as u64))
    }

    #[inline(always)]
    pub const fn pack_str(id: u32) -> FlatWord {
        FlatWord((TAG_STR << TAG_SHIFT) | (id as u64))
    }

    #[inline(always)]
    pub const fn pack_model(id: u32) -> FlatWord {
        FlatWord((TAG_MODEL << TAG_SHIFT) | (id as u64))
    }

    #[inline(always)]
    pub const fn pack_bset(base_id: u16, bits: u64) -> FlatWord {
        FlatWord((TAG_BSET << TAG_SHIFT) | (((base_id as u64) & 0xFFF) << BSET_BASE_SHIFT) | (bits & BSET_BITS_MASK))
    }

    #[inline(always)]
    pub const fn tag(self) -> u64 {
        self.0 >> TAG_SHIFT
    }

    #[inline(always)]
    pub const fn as_bool(self) -> bool {
        (self.0 & 1) != 0
    }

    #[inline(always)]
    pub const fn as_int(self) -> i32 {
        (self.0 as u32) as i32
    }

    #[inline(always)]
    pub const fn as_str(self) -> u32 {
        self.0 as u32
    }

    #[inline(always)]
    pub const fn as_model(self) -> u32 {
        self.0 as u32
    }

    #[inline(always)]
    pub const fn bset_base(self) -> u16 {
        ((self.0 >> BSET_BASE_SHIFT) & 0xFFF) as u16
    }

    #[inline(always)]
    pub const fn bset_bits(self) -> u64 {
        self.0 & BSET_BITS_MASK
    }

    #[inline]
    pub fn from_scalar(v: &Value) -> Option<FlatWord> {
        match v {
            Value::Bool(b) => Some(Self::pack_bool(*b)),
            Value::Int(i) => Some(Self::pack_int(*i)),
            Value::Str(id) => Some(Self::pack_str(*id)),
            Value::Model(id) if model_type(*id).is_none() => Some(Self::pack_model(*id)),
            _ => None,
        }
    }

    #[inline]
    pub fn to_scalar_value(self) -> Value {
        match self.tag() {
            TAG_BOOL => Value::Bool(self.as_bool()),
            TAG_INT => Value::Int(self.as_int()),
            TAG_STR => Value::Str(self.as_str()),
            TAG_MODEL => Value::Model(self.as_model()),
            _ => Value::Undef,
        }
    }

    #[inline]
    pub fn to_value(self, bases: &[BaseSet]) -> Value {
        match self.tag() {
            TAG_BOOL | TAG_INT | TAG_STR | TAG_MODEL => self.to_scalar_value(),
            TAG_BSET => {
                let base = &bases[self.bset_base() as usize];
                let mut mask = self.bset_bits();
                let mut elems = Vec::with_capacity(mask.count_ones() as usize);
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    elems.push(base.words[bit].to_scalar_value());
                    mask &= mask - 1;
                }
                Value::Set(Rc::new(elems))
            }
            _ => Value::Undef,
        }
    }

    #[inline(always)]
    pub fn hash_scalar_into(self, h: &mut Hasher) {
        match self.tag() {
            TAG_BOOL => h.write_u64(if self.as_bool() { 0x11 } else { 0x10 }),
            TAG_INT => {
                h.write_u64(0x20);
                h.write_u64(self.as_int() as i64 as u64);
            }
            TAG_STR => {
                h.write_u64(0x30);
                h.write_u64(str_fp_class(self.as_str()));
            }
            TAG_MODEL => {
                h.write_u64(0x40);
                h.write_u64(self.as_model() as u64);
            }
            _ => unreachable!("hash_scalar_into on non-scalar FlatWord"),
        }
    }

    #[inline]
    pub fn hash_into(self, h: &mut Hasher, bases: &[BaseSet]) {
        if self.tag() == TAG_BSET {
            let base = &bases[self.bset_base() as usize];
            let mut mask = self.bset_bits();
            h.write_u64(0x50);
            h.write_u64(mask.count_ones() as u64);
            while mask != 0 {
                let bit = mask.trailing_zeros() as usize;
                base.words[bit].hash_scalar_into(h);
                mask &= mask - 1;
            }
        } else {
            self.hash_scalar_into(h);
        }
    }
}

// ---------------------------------------------------------------------------------------------- Schema

#[derive(Clone, Debug)]
pub struct BaseSet {
    pub words: Box<[FlatWord]>,
}

impl BaseSet {
    pub fn from_sorted_values(elems: Vec<Value>) -> Option<BaseSet> {
        if elems.len() > MAX_BASE_ELEMS {
            return None;
        }
        let mut words = Vec::with_capacity(elems.len());
        for e in &elems {
            words.push(FlatWord::from_scalar(e)?);
        }
        Some(BaseSet { words: words.into_boxed_slice() })
    }

    #[inline]
    pub fn bit_of(&self, w: FlatWord) -> Option<usize> {
        self.words.iter().position(|&x| x == w)
    }

    pub fn encode_set(&self, base_id: u16, v: &Value) -> Option<FlatWord> {
        let mut mask = 0u64;
        match v {
            Value::Set(elems) => {
                for e in elems.iter() {
                    let w = FlatWord::from_scalar(e)?;
                    let bit = self.bit_of(w)?;
                    mask |= 1u64 << bit;
                }
            }
            Value::Interval(lo, hi) if *hi < *lo => {}
            _ => return None,
        }
        Some(FlatWord::pack_bset(base_id, mask))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DomSpec {
    /// 1..=len (`Value::Tuple`)
    Tuple1(usize),
    /// lo..lo+len (`Value::Fcn` with contiguous integer domain, lo != 1)
    IntRange { lo: i32, len: usize },
    /// record / string-keyed function (`Value::Fcn` with `Value::Str` keys sorted by intern id)
    StrDom { ids: Box<[u32]>, fp_classes: Box<[u64]> },
    /// untyped model-keyed function (`Value::Fcn` with `Value::Model` keys in normalized order)
    ModelDom { ids: Box<[u32]> },
}

impl DomSpec {
    #[inline]
    pub fn len(&self) -> usize {
        match self {
            DomSpec::Tuple1(n) | DomSpec::IntRange { len: n, .. } => *n,
            DomSpec::StrDom { ids, .. } | DomSpec::ModelDom { ids } => ids.len(),
        }
    }

    #[inline]
    pub fn lookup(&self, key: FlatWord) -> Option<usize> {
        match self {
            DomSpec::Tuple1(len) => {
                if key.tag() != TAG_INT {
                    return None;
                }
                let i = key.as_int();
                if i >= 1 && (i as usize) <= *len {
                    Some(i as usize - 1)
                } else {
                    None
                }
            }
            DomSpec::IntRange { lo, len } => {
                if key.tag() != TAG_INT {
                    return None;
                }
                let idx = (key.as_int() as i64) - (*lo as i64);
                if idx >= 0 && (idx as usize) < *len {
                    Some(idx as usize)
                } else {
                    None
                }
            }
            DomSpec::StrDom { ids, .. } => {
                if key.tag() != TAG_STR {
                    return None;
                }
                let id = key.as_str();
                ids.iter().position(|&x| x == id)
            }
            DomSpec::ModelDom { ids } => {
                if key.tag() != TAG_MODEL {
                    return None;
                }
                let id = key.as_model();
                ids.iter().position(|&x| x == id)
            }
        }
    }

    pub fn from_value_dom(dom: &[Value], is_tuple: bool) -> Option<DomSpec> {
        if dom.is_empty() {
            return None;
        }
        if is_tuple {
            return Some(DomSpec::Tuple1(dom.len()));
        }
        match &dom[0] {
            Value::Int(lo) => {
                let lo = *lo;
                for (i, d) in dom.iter().enumerate() {
                    match d {
                        Value::Int(k) if (*k as i64) == (lo as i64) + (i as i64) => {}
                        _ => return None,
                    }
                }
                Some(DomSpec::IntRange { lo, len: dom.len() })
            }
            Value::Str(_) => {
                let mut ids = Vec::with_capacity(dom.len());
                let mut fp_classes = Vec::with_capacity(dom.len());
                for d in dom {
                    let Value::Str(id) = d else { return None };
                    ids.push(*id);
                    fp_classes.push(str_fp_class(*id));
                }
                Some(DomSpec::StrDom { ids: ids.into_boxed_slice(), fp_classes: fp_classes.into_boxed_slice() })
            }
            Value::Model(_) => {
                let mut ids = Vec::with_capacity(dom.len());
                for d in dom {
                    let Value::Model(id) = d else { return None };
                    if model_type(*id).is_some() {
                        return None;
                    }
                    ids.push(*id);
                }
                Some(DomSpec::ModelDom { ids: ids.into_boxed_slice() })
            }
            _ => None,
        }
    }

    pub fn matches_value_slice(&self, slice: &[Value]) -> bool {
        if slice.len() != self.len() {
            return false;
        }
        match self {
            DomSpec::Tuple1(_) => false,
            DomSpec::IntRange { lo, .. } => slice.iter().enumerate().all(|(i, v)| matches!(v, Value::Int(k) if (*k as i64) == (*lo as i64) + (i as i64))),
            DomSpec::StrDom { ids, .. } => slice.iter().zip(ids.iter()).all(|(v, id)| matches!(v, Value::Str(x) if x == id)),
            DomSpec::ModelDom { ids } => slice.iter().zip(ids.iter()).all(|(v, id)| matches!(v, Value::Model(x) if x == id)),
        }
    }

    #[inline]
    pub fn key_words(&self) -> Vec<FlatWord> {
        match self {
            DomSpec::Tuple1(len) => (1..=*len as i32).map(FlatWord::pack_int).collect(),
            DomSpec::IntRange { lo, len } => (0..*len as i32).map(|i| FlatWord::pack_int(lo + i)).collect(),
            DomSpec::StrDom { ids, .. } => ids.iter().map(|&id| FlatWord::pack_str(id)).collect(),
            DomSpec::ModelDom { ids } => ids.iter().map(|&id| FlatWord::pack_model(id)).collect(),
        }
    }

    pub fn to_rc_dom(&self) -> Rc<Vec<Value>> {
        Rc::new(self.key_words().into_iter().map(FlatWord::to_scalar_value).collect())
    }

    #[inline]
    pub fn hash_key_into(&self, idx: usize, h: &mut Hasher) {
        match self {
            DomSpec::Tuple1(_) => {
                h.write_u64(0x20);
                h.write_u64((idx as u64) + 1);
            }
            DomSpec::IntRange { lo, .. } => {
                h.write_u64(0x20);
                h.write_u64((*lo as i64 + idx as i64) as u64);
            }
            DomSpec::StrDom { fp_classes, .. } => {
                h.write_u64(0x30);
                h.write_u64(fp_classes[idx]);
            }
            DomSpec::ModelDom { ids } => {
                h.write_u64(0x40);
                h.write_u64(ids[idx] as u64);
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ElemKind {
    Scalar,
    BitSet(u16),
}

#[derive(Clone, Debug)]
pub enum VarKind {
    Scalar,
    BitSet(u16),
    Fcn1D { dom: DomSpec, elem: ElemKind },
    Fcn2D { dom1: DomSpec, dom2: DomSpec, elem: ElemKind },
}

#[derive(Clone, Debug)]
pub struct VarLayout {
    pub offset: u16,
    pub width: u16,
    pub kind: VarKind,
}

#[derive(Clone, Debug)]
pub struct FlatSchema {
    pub vars: Box<[VarLayout]>,
    pub bases: Vec<BaseSet>,
    pub total_words: usize,
    pub nvars: usize,
}

impl FlatSchema {
    /// Infer a static-domain `FlatSchema` from the initial states and spec AST.
    /// Returns `None` if any variable uses dynamic structures, typed models, sets > 48 elements, or > 256 words.
    pub fn infer<S: AsRef<[Value]>>(inits: &[S], setup: &Setup) -> Option<FlatSchema> {
        if inits.is_empty() {
            return None;
        }
        let nvars = inits[0].as_ref().len();
        if nvars == 0 || nvars > MAX_FLAT_VARS {
            return None;
        }

        // Collect static candidate sets lazily (only if needed for empty-at-init BitSets)
        let mut global_cands: Option<CandidateInfo> = None;

        let mut bases: Vec<BaseSet> = Vec::new();
        let mut add_base = |elems: Vec<Value>| -> Option<u16> {
            let norm = Value::set_from(elems).ok()?;
            let Value::Set(rc) = norm else { return None };
            let bs = BaseSet::from_sorted_values(rc.to_vec())?;
            if let Some(pos) = bases.iter().position(|b| b.words == bs.words) {
                return Some(pos as u16);
            }
            if bases.len() >= 4096 {
                return None;
            }
            let id = bases.len() as u16;
            bases.push(bs);
            Some(id)
        };

        let mut vars = Vec::with_capacity(nvars);
        let mut offset = 0usize;

        for v in 0..nvars {
            let first = &inits[0].as_ref()[v];
            let layout = match first {
                Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => {
                    for st in inits {
                        FlatWord::from_scalar(&st.as_ref()[v])?;
                    }
                    VarLayout { offset: offset as u16, width: 1, kind: VarKind::Scalar }
                }
                Value::Set(_) => {
                    let mut elems = Vec::new();
                    for st in inits {
                        let Value::Set(s) = &st.as_ref()[v] else { return None };
                        for e in s.iter() {
                            FlatWord::from_scalar(e)?;
                            elems.push(e.clone());
                        }
                    }
                    let cands = global_cands.get_or_insert_with(|| collect_candidate_sets(setup));
                    extend_var_candidates(v, cands, &mut elems);
                    let bid = add_base(elems)?;
                    VarLayout { offset: offset as u16, width: 1, kind: VarKind::BitSet(bid) }
                }
                Value::Tuple(t0) => {
                    let len = t0.len();
                    if len == 0 || len > MAX_FLAT_WORDS {
                        return None;
                    }
                    for st in inits {
                        let Value::Tuple(t) = &st.as_ref()[v] else { return None };
                        if t.len() != len {
                            return None;
                        }
                    }
                    let dom1 = DomSpec::Tuple1(len);
                    infer_fcn_var(v, offset, dom1, inits, setup, &mut global_cands, &mut add_base)?
                }
                Value::Fcn(f0) => {
                    if f0.dom.is_empty() || f0.dom.len() > MAX_FLAT_WORDS {
                        return None;
                    }
                    let dom1 = DomSpec::from_value_dom(&f0.dom, false)?;
                    for st in inits {
                        let Value::Fcn(f) = &st.as_ref()[v] else { return None };
                        if !dom1.matches_value_slice(&f.dom) {
                            return None;
                        }
                    }
                    infer_fcn_var(v, offset, dom1, inits, setup, &mut global_cands, &mut add_base)?
                }
                _ => return None,
            };
            offset += layout.width as usize;
            if offset > MAX_FLAT_WORDS {
                return None;
            }
            vars.push(layout);
        }

        let schema = FlatSchema { vars: vars.into_boxed_slice(), bases, total_words: offset, nvars };
        // Sanity check: every initial state must encode cleanly
        let mut buf = vec![FlatWord::UNDEF; schema.total_words];
        for st in inits {
            if !schema.encode_state(st.as_ref(), &mut buf) {
                return None;
            }
        }
        Some(schema)
    }

    pub fn encode_state(&self, vals: &[Value], out: &mut [FlatWord]) -> bool {
        if vals.len() != self.nvars || out.len() < self.total_words {
            return false;
        }
        for (v, lay) in self.vars.iter().enumerate() {
            let off = lay.offset as usize;
            match &lay.kind {
                VarKind::Scalar => {
                    let Some(w) = FlatWord::from_scalar(&vals[v]) else { return false };
                    out[off] = w;
                }
                VarKind::BitSet(bid) => {
                    let Some(w) = self.bases[*bid as usize].encode_set(*bid, &vals[v]) else { return false };
                    out[off] = w;
                }
                VarKind::Fcn1D { dom, elem, .. } => {
                    let slice = match (&vals[v], dom) {
                        (Value::Tuple(t), DomSpec::Tuple1(len)) if t.len() == *len => &t.elems[..],
                        (Value::Fcn(f), _) if dom.matches_value_slice(&f.dom) => &f.vals[..],
                        _ => return false,
                    };
                    if !encode_elem_slice(&self.bases, *elem, slice, &mut out[off..off + lay.width as usize]) {
                        return false;
                    }
                }
                VarKind::Fcn2D { dom1, dom2, elem, .. } => {
                    let outer = match (&vals[v], dom1) {
                        (Value::Tuple(t), DomSpec::Tuple1(len)) if t.len() == *len => &t.elems[..],
                        (Value::Fcn(f), _) if dom1.matches_value_slice(&f.dom) => &f.vals[..],
                        _ => return false,
                    };
                    let stride = dom2.len();
                    for (r, row_val) in outer.iter().enumerate() {
                        let inner = match (row_val, dom2) {
                            (Value::Tuple(t), DomSpec::Tuple1(len)) if t.len() == *len => &t.elems[..],
                            (Value::Fcn(f), _) if dom2.matches_value_slice(&f.dom) => &f.vals[..],
                            _ => return false,
                        };
                        let dst = &mut out[off + r * stride..off + (r + 1) * stride];
                        if !encode_elem_slice(&self.bases, *elem, inner, dst) {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }

    pub fn materialize(&self, words: &[FlatWord]) -> Vec<Value> {
        let mut out = Vec::with_capacity(self.nvars);
        for lay in self.vars.iter() {
            let off = lay.offset as usize;
            let w = lay.width as usize;
            let val = match &lay.kind {
                VarKind::Scalar | VarKind::BitSet(_) => words[off].to_value(&self.bases),
                VarKind::Fcn1D { dom, .. } => materialize_1d(dom, &words[off..off + w], &self.bases),
                VarKind::Fcn2D { dom1, dom2, .. } => {
                    let stride = dom2.len();
                    let n1 = dom1.len();
                    let mut rows = Vec::with_capacity(n1);
                    for r in 0..n1 {
                        rows.push(materialize_1d(dom2, &words[off + r * stride..off + (r + 1) * stride], &self.bases));
                    }
                    match dom1 {
                        DomSpec::Tuple1(_) => Value::tuple(rows),
                        _ => {
                            let f = crate::value::Fcn::new(dom1.to_rc_dom(), rows);
                            f.norm_ok.set(true);
                            Value::Fcn(Rc::new(f))
                        }
                    }
                }
            };
            out.push(val);
        }
        out
    }

    #[inline]
    pub fn compute_var_fps(&self, words: &[FlatWord], out_fps: &mut [u64]) {
        for (v, lay) in self.vars.iter().enumerate() {
            out_fps[v] = self.var_sub_fp(lay, words);
        }
    }

    #[inline]
    fn var_sub_fp(&self, lay: &VarLayout, words: &[FlatWord]) -> u64 {
        let off = lay.offset as usize;
        match &lay.kind {
            VarKind::Scalar | VarKind::BitSet(_) => 0,
            VarKind::Fcn1D { dom, .. } => hash_1d_sub(dom, &words[off..off + lay.width as usize], &self.bases),
            VarKind::Fcn2D { dom1, dom2, .. } => hash_2d_sub(dom1, dom2, &words[off..off + lay.width as usize], &self.bases),
        }
    }

    /// Compute the 64-bit state fingerprint, reusing `cur_var_fps[v]` for clean variables and
    /// recomputing only variables whose bit is set in `dirty_mask`.
    /// Bit-for-bit identical to `bfs::state_fp` / `Value::hash_into`.
    #[inline]
    pub fn state_fp_incremental(&self, words: &[FlatWord], cur_var_fps: &[u64], dirty_mask: u64, out_var_fps: &mut [u64]) -> u64 {
        let mut h = Hasher::new();
        for (v, lay) in self.vars.iter().enumerate() {
            let off = lay.offset as usize;
            match &lay.kind {
                VarKind::Scalar => {
                    out_var_fps[v] = 0;
                    words[off].hash_scalar_into(&mut h);
                }
                VarKind::BitSet(_) => {
                    out_var_fps[v] = 0;
                    words[off].hash_into(&mut h, &self.bases);
                }
                VarKind::Fcn1D { dom, .. } => {
                    let sub = if (dirty_mask & (1u64 << v)) != 0 {
                        hash_1d_sub(dom, &words[off..off + lay.width as usize], &self.bases)
                    } else {
                        cur_var_fps[v]
                    };
                    out_var_fps[v] = sub;
                    h.write_u64(if matches!(dom, DomSpec::Tuple1(_)) { 0x60 } else { 0x70 });
                    h.write_u64(sub);
                }
                VarKind::Fcn2D { dom1, dom2, .. } => {
                    let sub = if (dirty_mask & (1u64 << v)) != 0 {
                        hash_2d_sub(dom1, dom2, &words[off..off + lay.width as usize], &self.bases)
                    } else {
                        cur_var_fps[v]
                    };
                    out_var_fps[v] = sub;
                    h.write_u64(if matches!(dom1, DomSpec::Tuple1(_)) { 0x60 } else { 0x70 });
                    h.write_u64(sub);
                }
            }
        }
        h.finish()
    }
}

fn encode_elem_slice(bases: &[BaseSet], elem: ElemKind, slice: &[Value], dst: &mut [FlatWord]) -> bool {
    match elem {
        ElemKind::Scalar => {
            for (i, v) in slice.iter().enumerate() {
                let Some(w) = FlatWord::from_scalar(v) else { return false };
                dst[i] = w;
            }
        }
        ElemKind::BitSet(bid) => {
            let b = &bases[bid as usize];
            for (i, v) in slice.iter().enumerate() {
                let Some(w) = b.encode_set(bid, v) else { return false };
                dst[i] = w;
            }
        }
    }
    true
}

fn materialize_1d(dom: &DomSpec, words: &[FlatWord], bases: &[BaseSet]) -> Value {
    let vals: Vec<Value> = words.iter().map(|w| w.to_value(bases)).collect();
    match dom {
        DomSpec::Tuple1(_) => {
            let vv = crate::value::ValVec::new(vals);
            vv.norm_ok.set(true);
            Value::Tuple(Rc::new(vv))
        }
        _ => {
            let f = crate::value::Fcn::new(dom.to_rc_dom(), vals);
            f.norm_ok.set(true);
            Value::Fcn(Rc::new(f))
        }
    }
}

#[inline]
fn hash_1d_sub(dom: &DomSpec, words: &[FlatWord], bases: &[BaseSet]) -> u64 {
    let mut hh = Hasher::new();
    match dom {
        DomSpec::Tuple1(len) => {
            hh.write_u64(0x60);
            hh.write_u64(*len as u64);
            for w in words {
                w.hash_into(&mut hh, bases);
            }
        }
        _ => {
            hh.write_u64(0x70);
            hh.write_u64(dom.len() as u64);
            for (i, w) in words.iter().enumerate() {
                dom.hash_key_into(i, &mut hh);
                w.hash_into(&mut hh, bases);
            }
        }
    }
    hh.finish().max(1)
}

#[inline]
fn hash_2d_sub(dom1: &DomSpec, dom2: &DomSpec, words: &[FlatWord], bases: &[BaseSet]) -> u64 {
    let mut hh = Hasher::new();
    let stride = dom2.len();
    let tag2 = if matches!(dom2, DomSpec::Tuple1(_)) { 0x60 } else { 0x70 };
    match dom1 {
        DomSpec::Tuple1(len) => {
            hh.write_u64(0x60);
            hh.write_u64(*len as u64);
            for r in 0..*len {
                let sub = hash_1d_sub(dom2, &words[r * stride..(r + 1) * stride], bases);
                hh.write_u64(tag2);
                hh.write_u64(sub);
            }
        }
        _ => {
            hh.write_u64(0x70);
            hh.write_u64(dom1.len() as u64);
            for r in 0..dom1.len() {
                dom1.hash_key_into(r, &mut hh);
                let sub = hash_1d_sub(dom2, &words[r * stride..(r + 1) * stride], bases);
                hh.write_u64(tag2);
                hh.write_u64(sub);
            }
        }
    }
    hh.finish().max(1)
}

fn infer_fcn_var<S: AsRef<[Value]>, F>(
    v: usize,
    offset: usize,
    dom1: DomSpec,
    inits: &[S],
    setup: &Setup,
    global_cands: &mut Option<CandidateInfo>,
    add_base: &mut F,
) -> Option<VarLayout>
where
    F: FnMut(Vec<Value>) -> Option<u16>,
{
    let n1 = dom1.len();
    let elem0 = match &inits[0].as_ref()[v] {
        Value::Tuple(t) => &t.elems[0],
        Value::Fcn(f) => &f.vals[0],
        _ => return None,
    };
    match elem0 {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => {
            for st in inits {
                let vals = fcn_slice(&st.as_ref()[v])?;
                for e in vals {
                    FlatWord::from_scalar(e)?;
                }
            }
            Some(VarLayout { offset: offset as u16, width: n1 as u16, kind: VarKind::Fcn1D { dom: dom1, elem: ElemKind::Scalar } })
        }
        Value::Set(_) => {
            let mut elems = Vec::new();
            for st in inits {
                let vals = fcn_slice(&st.as_ref()[v])?;
                for e in vals {
                    let Value::Set(s) = e else { return None };
                    for x in s.iter() {
                        FlatWord::from_scalar(x)?;
                        elems.push(x.clone());
                    }
                }
            }
            let cands = global_cands.get_or_insert_with(|| collect_candidate_sets(setup));
            extend_var_candidates(v, cands, &mut elems);
            let bid = add_base(elems)?;
            Some(VarLayout { offset: offset as u16, width: n1 as u16, kind: VarKind::Fcn1D { dom: dom1, elem: ElemKind::BitSet(bid) } })
        }
        Value::Tuple(t2) => {
            let n2 = t2.len();
            if n2 == 0 || n1 * n2 > MAX_FLAT_WORDS {
                return None;
            }
            let dom2 = DomSpec::Tuple1(n2);
            infer_fcn2d_var(v, offset, dom1, dom2, inits, setup, global_cands, add_base)
        }
        Value::Fcn(f2) => {
            if f2.dom.is_empty() || n1 * f2.dom.len() > MAX_FLAT_WORDS {
                return None;
            }
            let dom2 = DomSpec::from_value_dom(&f2.dom, false)?;
            infer_fcn2d_var(v, offset, dom1, dom2, inits, setup, global_cands, add_base)
        }
        _ => None,
    }
}

fn infer_fcn2d_var<S: AsRef<[Value]>, F>(
    v: usize,
    offset: usize,
    dom1: DomSpec,
    dom2: DomSpec,
    inits: &[S],
    setup: &Setup,
    global_cands: &mut Option<CandidateInfo>,
    add_base: &mut F,
) -> Option<VarLayout>
where
    F: FnMut(Vec<Value>) -> Option<u16>,
{
    let n1 = dom1.len();
    let n2 = dom2.len();
    let elem0 = &fcn_slice(fcn_slice(&inits[0].as_ref()[v])?.first()?)?[0];
    let elem = match elem0 {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => {
            for st in inits {
                for r in fcn_slice(&st.as_ref()[v])? {
                    let s2 = fcn_slice(r)?;
                    if !matches!(&dom2, DomSpec::Tuple1(l) if *l == s2.len()) {
                        let Value::Fcn(f) = r else { return None };
                        if !dom2.matches_value_slice(&f.dom) {
                            return None;
                        }
                    }
                    for e in s2 {
                        FlatWord::from_scalar(e)?;
                    }
                }
            }
            ElemKind::Scalar
        }
        Value::Set(_) => {
            let mut elems = Vec::new();
            for st in inits {
                for r in fcn_slice(&st.as_ref()[v])? {
                    let s2 = fcn_slice(r)?;
                    if !matches!(&dom2, DomSpec::Tuple1(l) if *l == s2.len()) {
                        let Value::Fcn(f) = r else { return None };
                        if !dom2.matches_value_slice(&f.dom) {
                            return None;
                        }
                    }
                    for e in s2 {
                        let Value::Set(s) = e else { return None };
                        for x in s.iter() {
                            FlatWord::from_scalar(x)?;
                            elems.push(x.clone());
                        }
                    }
                }
            }
            let cands = global_cands.get_or_insert_with(|| collect_candidate_sets(setup));
            extend_var_candidates(v, cands, &mut elems);
            ElemKind::BitSet(add_base(elems)?)
        }
        _ => return None,
    };
    Some(VarLayout {
        offset: offset as u16,
        width: (n1 * n2) as u16,
        kind: VarKind::Fcn2D { dom1, dom2, elem },
    })
}

fn fcn_slice(v: &Value) -> Option<&[Value]> {
    match v {
        Value::Tuple(t) => Some(&t.elems),
        Value::Fcn(f) => Some(&f.vals),
        _ => None,
    }
}

struct CandidateInfo {
    per_var: HashMap<usize, Vec<Value>>,
    all_sets: Vec<Value>,
}

fn extend_var_candidates(var: usize, info: &CandidateInfo, out: &mut Vec<Value>) {
    if let Some(v) = info.per_var.get(&var) {
        out.extend(v.iter().cloned());
    } else {
        out.extend(info.all_sets.iter().cloned());
    }
}

/// Scan `invariants`, `constraints`, and `next` for small constant scalar sets used with BitSet variables.
fn collect_candidate_sets(setup: &Setup) -> CandidateInfo {
    let mut info = CandidateInfo { per_var: HashMap::new(), all_sets: Vec::new() };
    let mut seen_defs: HashSet<usize> = HashSet::new();
    let empty = setup.ev.empty();

    fn try_const_set(ex: &Ex, setup: &Setup, empty: &[Value], out: &mut Vec<Value>) {
        let val = match &**ex {
            Node::Const(v) => Some(v.clone()),
            Node::Fold(_, c) => {
                let cached = c.borrow().clone();
                cached.or_else(|| setup.ev.eval(ex, empty, empty).ok())
            }
            Node::Call(d, args) if args.is_empty() && d.level == sem::Level::Const && d.native.get().is_none() => {
                let cached = d.cache.borrow().clone();
                cached.or_else(|| setup.ev.eval(ex, empty, empty).ok())
            }
            Node::SetEnum(es) if es.iter().all(|x| matches!(&**x, Node::Const(_))) => {
                let mut vs = Vec::with_capacity(es.len());
                for x in es.iter() {
                    if let Node::Const(v) = &**x {
                        vs.push(v.clone());
                    }
                }
                Value::set_from(vs).ok()
            }
            _ => None,
        };
        if let Some(v) = val {
            match &v {
                Value::Set(s) if s.len() <= MAX_BASE_ELEMS && s.iter().all(|e| FlatWord::from_scalar(e).is_some()) => {
                    out.extend(s.iter().cloned());
                }
                Value::Interval(lo, hi) if *hi >= *lo && (*hi as i64 - *lo as i64) < MAX_BASE_ELEMS as i64 => {
                    out.extend((*lo..=*hi).map(Value::Int));
                }
                _ => {}
            }
        }
    }

    fn var_of_expr(ex: &Ex) -> Option<usize> {
        match &**ex {
            Node::Var(i) | Node::PrimedVar(i, _) => Some(*i as usize),
            Node::FcnApply(f, _) | Node::Record(f, _) => var_of_expr(f),
            _ => None,
        }
    }

    fn walk(ex: &Ex, setup: &Setup, empty: &[Value], seen: &mut HashSet<usize>, info: &mut CandidateInfo, target: Option<usize>, depth: u32) {
        if depth > 40 {
            return;
        }
        match &**ex {
            Node::Memo(m) => walk(&m.inner, setup, empty, seen, info, target, depth + 1),
            Node::Fold(inner, _) => {
                if let Some(v) = target {
                    let mut tmp = Vec::new();
                    try_const_set(ex, setup, empty, &mut tmp);
                    info.per_var.entry(v).or_default().extend(tmp);
                } else {
                    try_const_set(ex, setup, empty, &mut info.all_sets);
                }
                walk(inner, setup, empty, seen, info, target, depth + 1);
            }
            Node::Const(_) => {
                if let Some(v) = target {
                    let mut tmp = Vec::new();
                    try_const_set(ex, setup, empty, &mut tmp);
                    info.per_var.entry(v).or_default().extend(tmp);
                } else {
                    try_const_set(ex, setup, empty, &mut info.all_sets);
                }
            }
            Node::SetEnum(es) => {
                if let Some(v) = target {
                    let mut tmp = Vec::new();
                    try_const_set(ex, setup, empty, &mut tmp);
                    info.per_var.entry(v).or_default().extend(tmp);
                }
                for e in es.iter() {
                    walk(e, setup, empty, seen, info, target, depth + 1);
                }
            }
            Node::Bi(B::Subset, es) => {
                for e in es.iter() {
                    walk(e, setup, empty, seen, info, target, depth + 1);
                }
            }
            Node::Bi(B::SetMinus | B::Union | B::Intersect, es) => {
                for e in es.iter() {
                    walk(e, setup, empty, seen, info, target, depth + 1);
                }
            }
            Node::In(l, r) => {
                let tv = var_of_expr(l).or(target);
                walk(r, setup, empty, seen, info, tv, depth + 1);
            }
            Node::Eq(l, r) => {
                let tv = var_of_expr(l).or_else(|| var_of_expr(r)).or(target);
                walk(l, setup, empty, seen, info, tv, depth + 1);
                walk(r, setup, empty, seen, info, tv, depth + 1);
            }
            Node::SetOfFcns(_, r) => walk(r, setup, empty, seen, info, target, depth + 1),
            Node::Except(en) => {
                let tv = var_of_expr(&en.f).or(target);
                for sp in en.specs.iter() {
                    walk(&sp.val, setup, empty, seen, info, tv, depth + 1);
                }
            }
            Node::And(es) | Node::Or(es) | Node::Tuple(es) => {
                for e in es.iter() {
                    walk(e, setup, empty, seen, info, target, depth + 1);
                }
            }
            Node::Not(x) | Node::LetScope(_, x) | Node::LetUse(_, x) => walk(x, setup, empty, seen, info, target, depth + 1),
            Node::If(c, t, f) => {
                walk(c, setup, empty, seen, info, target, depth + 1);
                walk(t, setup, empty, seen, info, target, depth + 1);
                walk(f, setup, empty, seen, info, target, depth + 1);
            }
            Node::Exists(bs, body) | Node::Forall(bs, body) => {
                for b in bs.iter() {
                    walk(&b.set, setup, empty, seen, info, None, depth + 1);
                }
                walk(body, setup, empty, seen, info, target, depth + 1);
            }
            Node::Call(d, args) => {
                if d.nparams == 0 && d.level == sem::Level::Const && d.native.get().is_none() {
                    if let Some(v) = target {
                        let mut tmp = Vec::new();
                        try_const_set(ex, setup, empty, &mut tmp);
                        info.per_var.entry(v).or_default().extend(tmp);
                    } else {
                        try_const_set(ex, setup, empty, &mut info.all_sets);
                    }
                }
                for a in args.iter() {
                    if let Arg::Val(e, _) | Arg::State(e, _) | Arg::ValClosed(e) = a {
                        walk(e, setup, empty, seen, info, None, depth + 1);
                    }
                }
                if d.native.get().is_none() && seen.insert(d.id) {
                    if let Some(b) = d.body.borrow().as_ref() {
                        walk(b, setup, empty, seen, info, target, depth + 1);
                    }
                }
            }
            Node::InlineCall { assigns, body } => {
                for (_, a) in assigns.iter() {
                    if let Arg::Val(e, _) | Arg::State(e, _) | Arg::ValClosed(e) = a {
                        walk(e, setup, empty, seen, info, None, depth + 1);
                    }
                }
                walk(body, setup, empty, seen, info, target, depth + 1);
            }
            _ => {}
        }
    }

    for top in setup.invariants.iter().chain(setup.constraints.iter()).chain(setup.next.iter()) {
        walk(&top.ex, setup, &empty, &mut seen_defs, &mut info, None, 0);
    }
    info
}

// ---------------------------------------------------------------------------------------------- FlatProg IR

#[derive(Clone, Copy, Debug)]
pub enum FlatErr {
    Fallback,
}

pub type FR<T> = Result<T, FlatErr>;

#[derive(Clone, Debug)]
pub enum RangePred {
    Bool,
    Int,
    Nat,
    ConstSet(Box<[FlatWord]>),
    IntRange(i32, i32),
    BitSet { base_id: u16, allowed_mask: u64, non_empty: bool },
}

impl RangePred {
    #[inline]
    pub fn holds(&self, w: FlatWord) -> FR<bool> {
        match self {
            RangePred::Bool => Ok(w.tag() == TAG_BOOL),
            RangePred::Int => Ok(w.tag() == TAG_INT),
            RangePred::Nat => Ok(w.tag() == TAG_INT && w.as_int() >= 0),
            RangePred::ConstSet(items) => {
                if w.tag() == TAG_MODEL {
                    return Ok(items.contains(&w));
                }
                for item in items.iter() {
                    if item.tag() == w.tag() && *item == w {
                        return Ok(true);
                    }
                    if item.tag() != w.tag() && item.tag() != TAG_MODEL {
                        return Err(FlatErr::Fallback);
                    }
                }
                Ok(false)
            }
            RangePred::IntRange(lo, hi) => {
                if w.tag() != TAG_INT {
                    return Err(FlatErr::Fallback);
                }
                let x = w.as_int();
                Ok(x >= *lo && x <= *hi)
            }
            RangePred::BitSet { base_id, allowed_mask, non_empty } => {
                if w.tag() != TAG_BSET || w.bset_base() != *base_id {
                    return Err(FlatErr::Fallback);
                }
                let bits = w.bset_bits();
                Ok((bits & !*allowed_mask) == 0 && (!*non_empty || bits != 0))
            }
        }
    }
}

#[derive(Clone, Debug)]
pub enum FDom {
    ConstList(Box<[FlatWord]>),
    /// `ConstList \ {elem}` (preserves order)
    ConstListExcept(Box<[FlatWord]>, Box<FExpr>),
    IntRange { lo: i32, hi: i32 },
    BitSetExpr { expr: Box<FExpr>, base_id: u16 },
    Filtered { base: Box<FDom>, local: u16, pred: Box<FExpr> },
}

#[derive(Clone, Debug)]
pub enum FExpr {
    Const(FlatWord),
    Local(u16),
    /// Direct read of slot `slot` (either `cur[slot]` when `!primed`, or `next[slot]` after checking `assigned_mask & (1 << var)`).
    VarSlot { slot: u16, var: u8, primed: bool },
    FcnIdx1 { offset: u16, dom_idx: u16, var: u8, primed: bool, idx: Box<FExpr> },
    FcnIdx2 { offset: u16, dom1_idx: u16, dom2_idx: u16, stride: u16, var: u8, primed: bool, idx1: Box<FExpr>, idx2: Box<FExpr> },
    Arith(ArithOp, Box<FExpr>, Box<FExpr>),
    Not(Box<FExpr>),
    And(Box<[FExpr]>),
    Or(Box<[FExpr]>),
    Implies(Box<FExpr>, Box<FExpr>),
    Equiv(Box<FExpr>, Box<FExpr>),
    Eq(Box<FExpr>, Box<FExpr>),
    Neq(Box<FExpr>, Box<FExpr>),
    If(Box<FExpr>, Box<FExpr>, Box<FExpr>),
    In(Box<FExpr>, Box<FDom>),
    InRange(Box<FExpr>, RangePred),
    BitSetSingleton(Box<FExpr>, u16),
    BitSetCup(Box<FExpr>, Box<FExpr>, u16),
    BitSetCap(Box<FExpr>, Box<FExpr>, u16),
    BitSetDiff(Box<FExpr>, Box<FExpr>, u16),
    BitSetCard(Box<FExpr>),
    Forall { local: u16, dom: FDom, body: Box<FExpr> },
    Exists { local: u16, dom: FDom, body: Box<FExpr> },
    FilterCard { local: u16, dom: FDom, pred: Box<FExpr> },
    FoldSum { offset: u16, dom_idx: u16, over: FDom },
    AllInRange { offset: u16, len: u16, pred: RangePred },
    RcdFieldsCheck { offset: u16, fields: Box<[(u16, RangePred)]> },
    LetLocal { local: u16, val: Box<FExpr>, body: Box<FExpr> },
}

#[derive(Clone, Debug)]
pub enum FAct {
    Guard(FExpr),
    Seq(Box<[FAct]>),
    Choice(Box<[FAct]>),
    Switch { discr: FExpr, arms: Box<[(FlatWord, FAct)]> },
    Exists { local: u16, dom: FDom, body: Box<FAct> },
    If(FExpr, Box<FAct>, Box<FAct>),
    Unchanged(u64),
    AssignScalar { var: u8, offset: u16, val: FExpr, expect_bset: Option<u16> },
    AssignRecord { var: u8, offset: u16, fields: Box<[FExpr]>, expect_bsets: Box<[Option<u16>]> },
    AssignExcept1 { var: u8, offset: u16, dom_idx: u16, idx: FExpr, val: FExpr, at_local: Option<u16>, expect_bset: Option<u16> },
    AssignExcept2 { var: u8, offset: u16, dom1_idx: u16, dom2_idx: u16, stride: u16, idx1: FExpr, idx2: FExpr, val: FExpr, at_local: Option<u16>, expect_bset: Option<u16> },
    LetLocal { local: u16, val: FExpr, body: Box<FAct> },
}

#[derive(Clone, Debug)]
pub struct FlatConj {
    pub expr: FExpr,
    pub var_mask: u64,
}

#[derive(Clone, Debug)]
pub struct FlatProg {
    pub schema: FlatSchema,
    pub doms: Vec<DomSpec>,
    pub next: FAct,
    pub constraints: Vec<FlatConj>,
    pub invariants: Vec<FlatConj>,
    pub all_vars_mask: u64,
    pub nlocals: usize,
}

pub const MAX_LOCALS: usize = 32;

// ---------------------------------------------------------------------------------------------- Compiler

enum SlotBind {
    Local(u16),
    Expr(Ex, Box<CompileEnv>),
    TupleLit(Vec<Ex>, Box<CompileEnv>),
}

#[derive(Clone)]
struct CompileEnv {
    slots: HashMap<u32, Rc<SlotBind>>,
    ops: HashMap<u32, OpRef>,
}

impl CompileEnv {
    fn empty() -> CompileEnv {
        CompileEnv { slots: HashMap::new(), ops: HashMap::new() }
    }
}

struct ProgCompiler<'a> {
    setup: &'a Setup,
    schema: FlatSchema,
    doms: Vec<DomSpec>,
    next_local: u16,
    empty_vals: Rc<Vec<Value>>,
    const_cache: HashMap<usize, Value>,
    call_stack: Vec<usize>,
}

impl<'a> ProgCompiler<'a> {
    fn with_call<T>(&mut self, id: usize, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        if self.call_stack.contains(&id) || self.call_stack.len() >= 32 {
            return None;
        }
        self.call_stack.push(id);
        let r = f(self);
        self.call_stack.pop();
        r
    }

    fn alloc_local(&mut self) -> Option<u16> {
        let s = self.next_local;
        if s as usize >= MAX_LOCALS {
            return None;
        }
        self.next_local += 1;
        Some(s)
    }

    fn add_dom(&mut self, dom: DomSpec) -> u16 {
        if let Some(pos) = self.doms.iter().position(|d| d == &dom) {
            return pos as u16;
        }
        let id = self.doms.len() as u16;
        self.doms.push(dom);
        id
    }

    fn var_bset_id(&self, var: usize) -> Option<u16> {
        match &self.schema.vars[var].kind {
            VarKind::BitSet(bid)
            | VarKind::Fcn1D { elem: ElemKind::BitSet(bid), .. }
            | VarKind::Fcn2D { elem: ElemKind::BitSet(bid), .. } => Some(*bid),
            _ => None,
        }
    }

    fn unwrap<'e>(&self, mut ex: &'e Ex) -> &'e Ex {
        for _ in 0..256 {
            match &**ex {
                Node::Memo(m) => ex = &m.inner,
                Node::LetUse(_, inner) => ex = inner,
                _ => return ex,
            }
        }
        ex
    }

    fn eval_const(&mut self, ex: &Ex) -> Option<Value> {
        let key = Rc::as_ptr(ex) as usize;
        if let Some(v) = self.const_cache.get(&key) {
            return Some(v.clone());
        }
        let v = match &**ex {
            Node::Const(v) => Some(v.clone()),
            Node::Fold(_, cache) => {
                let cached = cache.borrow().clone();
                cached.or_else(|| self.setup.ev.eval(ex, &self.empty_vals, &self.empty_vals).ok())
            }
            Node::Call(d, args) if args.is_empty() && d.level == sem::Level::Const && d.native.get().is_none() => {
                let cached = d.cache.borrow().clone();
                cached.or_else(|| self.setup.ev.eval(ex, &self.empty_vals, &self.empty_vals).ok())
            }
            _ => None,
        }?;
        self.const_cache.insert(key, v.clone());
        Some(v)
    }

    fn const_to_word(&mut self, ex: &Ex) -> Option<FlatWord> {
        let v = self.eval_const(ex)?;
        FlatWord::from_scalar(&v)
    }

    fn const_to_set_words(&mut self, ex: &Ex) -> Option<(Vec<FlatWord>, bool)> {
        let v = self.eval_const(ex)?;
        if let Value::Interval(lo, hi) = &v {
            if (*hi as i64) - (*lo as i64) > 256 {
                return None;
            }
            let words = (*lo..=*hi).map(FlatWord::pack_int).collect();
            return Some((words, true));
        }
        if !v.is_set_like() || !v.is_finite() {
            return None;
        }
        let elems = v.enumerate().ok()?;
        if elems.len() > 256 {
            return None;
        }
        let mut words = Vec::with_capacity(elems.len());
        for e in elems.iter() {
            words.push(FlatWord::from_scalar(e)?);
        }
        Some((words, false))
    }

    /// Find matching `base_id` for a constant set literal (empty set matches `hint_base` or any base).
    fn find_bset_for_values(&self, elems: &[Value], hint_base: Option<u16>) -> Option<FlatWord> {
        if let Some(bid) = hint_base {
            let b = &self.schema.bases[bid as usize];
            let mut mask = 0u64;
            let mut ok = true;
            for e in elems {
                let Some(w) = FlatWord::from_scalar(e) else { ok = false; break };
                let Some(bit) = b.bit_of(w) else { ok = false; break };
                mask |= 1u64 << bit;
            }
            if ok {
                return Some(FlatWord::pack_bset(bid, mask));
            }
        }
        for (bid, b) in self.schema.bases.iter().enumerate() {
            let mut mask = 0u64;
            let mut ok = true;
            for e in elems {
                let Some(w) = FlatWord::from_scalar(e) else { ok = false; break };
                let Some(bit) = b.bit_of(w) else { ok = false; break };
                mask |= 1u64 << bit;
            }
            if ok {
                return Some(FlatWord::pack_bset(bid as u16, mask));
            }
        }
        None
    }

    fn infer_bset_expr(&mut self, ex: &Ex, env: &CompileEnv) -> Option<u16> {
        let ex = self.unwrap(ex);
        match &**ex {
            Node::Var(i) | Node::PrimedVar(i, _) => self.var_bset_id(*i as usize),
            Node::FcnApply(f, _) => self.infer_bset_expr(f, env),
            Node::Local(s) => match env.slots.get(s).map(|b| &**b) {
                Some(SlotBind::Expr(inner, ienv)) => self.infer_bset_expr(inner, ienv),
                _ => None,
            },
            Node::Bi(B::Union | B::Intersect | B::SetMinus, es) if es.len() == 2 => {
                self.infer_bset_expr(&es[0], env).or_else(|| self.infer_bset_expr(&es[1], env))
            }
            _ => None,
        }
    }

    fn compile_bset_expr(&mut self, ex: &Ex, env: &CompileEnv, base_id: u16) -> Option<FExpr> {
        let ex = self.unwrap(ex);
        if let Some(v) = self.eval_const(ex) {
            if let Ok(elems) = v.enumerate() {
                if let Some(w) = self.find_bset_for_values(&elems, Some(base_id)) {
                    return Some(FExpr::Const(w));
                }
            }
        }
        match &**ex {
            Node::SetEnum(es) => {
                if es.is_empty() {
                    return Some(FExpr::Const(FlatWord::pack_bset(base_id, 0)));
                }
                if es.len() == 1 {
                    let elem = self.compile_expr(&es[0], env, None)?;
                    return Some(FExpr::BitSetSingleton(Box::new(elem), base_id));
                }
                let mut acc = FExpr::BitSetSingleton(Box::new(self.compile_expr(&es[0], env, None)?), base_id);
                for x in &es[1..] {
                    let s = FExpr::BitSetSingleton(Box::new(self.compile_expr(x, env, None)?), base_id);
                    acc = FExpr::BitSetCup(Box::new(acc), Box::new(s), base_id);
                }
                Some(acc)
            }
            Node::Bi(B::Union, es) if es.len() == 2 => {
                let a = self.compile_bset_expr(&es[0], env, base_id)?;
                let b = self.compile_bset_expr(&es[1], env, base_id)?;
                Some(FExpr::BitSetCup(Box::new(a), Box::new(b), base_id))
            }
            Node::Bi(B::Intersect, es) if es.len() == 2 => {
                let a = self.compile_bset_expr(&es[0], env, base_id)?;
                let b = self.compile_bset_expr(&es[1], env, base_id)?;
                Some(FExpr::BitSetCap(Box::new(a), Box::new(b), base_id))
            }
            Node::Bi(B::SetMinus, es) if es.len() == 2 => {
                let a = self.compile_bset_expr(&es[0], env, base_id)?;
                let b = self.compile_bset_expr(&es[1], env, base_id)?;
                Some(FExpr::BitSetDiff(Box::new(a), Box::new(b), base_id))
            }
            _ => {
                let e = self.compile_expr(ex, env, Some(base_id))?;
                Some(e)
            }
        }
    }

    fn compile_dom(&mut self, ex: &Ex, env: &CompileEnv) -> Option<FDom> {
        let ex = self.unwrap(ex);
        if let Some(v) = self.eval_const(ex) {
            if let Value::Interval(lo, hi) = v {
                if hi < lo {
                    return Some(FDom::ConstList(Box::new([])));
                }
                return Some(FDom::IntRange { lo, hi });
            }
            if v.is_set_like() && v.is_finite() {
                let elems = v.enumerate().ok()?;
                let mut words = Vec::with_capacity(elems.len());
                for e in elems.iter() {
                    words.push(FlatWord::from_scalar(e)?);
                }
                return Some(FDom::ConstList(words.into_boxed_slice()));
            }
        }
        match &**ex {
            Node::Arith(ArithOp::DotDot, a, b, _) => {
                let lo = match self.compile_expr(a, env, None)? {
                    FExpr::Const(w) if w.tag() == TAG_INT => w.as_int(),
                    _ => return None,
                };
                let hi = match self.compile_expr(b, env, None)? {
                    FExpr::Const(w) if w.tag() == TAG_INT => w.as_int(),
                    _ => return None,
                };
                if hi < lo {
                    Some(FDom::ConstList(Box::new([])))
                } else {
                    Some(FDom::IntRange { lo, hi })
                }
            }
            Node::Bi(B::SetMinus, es) if es.len() == 2 => {
                if let Some(bid) = self.infer_bset_expr(ex, env) {
                    if let Some(expr) = self.compile_bset_expr(ex, env, bid) {
                        return Some(FDom::BitSetExpr { expr: Box::new(expr), base_id: bid });
                    }
                }
                let base = self.compile_dom(&es[0], env)?;
                let rhs = self.unwrap(&es[1]);
                if let Node::SetEnum(items) = &**rhs {
                    if items.len() == 1 {
                        let ex_elem = self.compile_expr(&items[0], env, None)?;
                        if let FDom::ConstList(words) = base {
                            return Some(FDom::ConstListExcept(words, Box::new(ex_elem)));
                        }
                        if let FDom::IntRange { lo, hi } = base {
                            if (hi as i64) - (lo as i64) <= 256 {
                                let words: Vec<FlatWord> = (lo..=hi).map(FlatWord::pack_int).collect();
                                return Some(FDom::ConstListExcept(words.into_boxed_slice(), Box::new(ex_elem)));
                            }
                        }
                        let l = self.alloc_local()?;
                        return Some(FDom::Filtered {
                            base: Box::new(base),
                            local: l,
                            pred: Box::new(FExpr::Neq(Box::new(FExpr::Local(l)), Box::new(ex_elem))),
                        });
                    }
                    if !items.is_empty() {
                        let mut conds = Vec::with_capacity(items.len());
                        let l = self.alloc_local()?;
                        for it in items.iter() {
                            let fe = self.compile_expr(it, env, None)?;
                            conds.push(FExpr::Neq(Box::new(FExpr::Local(l)), Box::new(fe)));
                        }
                        return Some(FDom::Filtered {
                            base: Box::new(base),
                            local: l,
                            pred: Box::new(FExpr::And(conds.into_boxed_slice())),
                        });
                    }
                    return Some(base);
                }
                if let Some((words, _)) = self.const_to_set_words(rhs) {
                    if let FDom::IntRange { lo, hi } = base {
                        if (hi as i64) - (lo as i64) <= 256 {
                            let filtered: Vec<FlatWord> = (lo..=hi).map(FlatWord::pack_int).filter(|w| !words.contains(w)).collect();
                            return Some(FDom::ConstList(filtered.into_boxed_slice()));
                        }
                    }
                    if let FDom::ConstList(base_w) = base {
                        let filtered: Vec<FlatWord> = base_w.iter().copied().filter(|w| !words.contains(w)).collect();
                        return Some(FDom::ConstList(filtered.into_boxed_slice()));
                    }
                }
                None
            }
            Node::SubsetOf(sub) => {
                if sub.bound.tuple || sub.bound.nvars != 1 {
                    return None;
                }
                let base = self.compile_dom(&sub.bound.set, env)?;
                let local = self.alloc_local()?;
                let mut inner_env = env.clone();
                inner_env.slots.insert(sub.bound.slot, Rc::new(SlotBind::Local(local)));
                let pred = self.compile_expr(&sub.pred, &inner_env, None)?;
                Some(FDom::Filtered { base: Box::new(base), local, pred: Box::new(pred) })
            }
            Node::SetEnum(es) => {
                let mut words = Vec::with_capacity(es.len());
                for x in es.iter() {
                    words.push(self.const_to_word(x)?);
                }
                let mut vals = Vec::with_capacity(words.len());
                for x in es.iter() {
                    vals.push(self.eval_const(x)?);
                }
                let Value::Set(norm) = Value::set_from(vals).ok()? else { return None };
                let norm_words: Option<Vec<FlatWord>> = norm.iter().map(FlatWord::from_scalar).collect();
                Some(FDom::ConstList(norm_words?.into_boxed_slice()))
            }
            Node::Call(d, args) if d.native.get().is_none() && d.body.borrow().is_some() && !d.is_fcn => {
                let body = d.body.borrow().as_ref()?.clone();
                if d.nparams != args.len() {
                    return None;
                }
                let mut callee = CompileEnv::empty();
                for (i, a) in args.iter().enumerate() {
                    let slot = i as u32;
                    match a {
                        Arg::Op(op) => {
                            let resolved = match op {
                                OpRef::Local(ls) => env.ops.get(ls)?.clone(),
                                other => other.clone(),
                            };
                            callee.ops.insert(slot, resolved);
                        }
                        Arg::Val(e, _) | Arg::State(e, _) | Arg::ValClosed(e) => {
                            callee.slots.insert(slot, Rc::new(SlotBind::Expr(e.clone(), Box::new(env.clone()))));
                        }
                    }
                }
                self.with_call(d.id, |this| this.compile_dom(&body, &callee))
            }
            Node::InlineCall { assigns, body } => {
                let mut inner = env.clone();
                for (slot, a) in assigns.iter() {
                    match a {
                        Arg::Val(e, _) | Arg::State(e, _) | Arg::ValClosed(e) => {
                            inner.slots.insert(*slot, Rc::new(SlotBind::Expr(e.clone(), Box::new(env.clone()))));
                        }
                        Arg::Op(op) => {
                            inner.ops.insert(*slot, op.clone());
                        }
                    }
                }
                self.compile_dom(body, &inner)
            }
            Node::Local(s) => match env.slots.get(s).map(|b| &**b) {
                Some(SlotBind::Expr(inner, ienv)) => self.compile_dom(inner, ienv),
                _ => None,
            },
            _ => {
                let bid = self.infer_bset_expr(ex, env)?;
                let expr = self.compile_bset_expr(ex, env, bid)?;
                Some(FDom::BitSetExpr { expr: Box::new(expr), base_id: bid })
            }
        }
    }

    fn inline_call_env(&mut self, d: &Rc<CompiledDef>, args: &[Arg], caller_env: &CompileEnv) -> Option<(Ex, CompileEnv, Vec<(u16, FExpr)>)> {
        let body = d.body.borrow().as_ref()?.clone();
        if d.nparams != args.len() {
            return None;
        }
        let mut callee = CompileEnv::empty();
        let mut eager = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let slot = i as u32;
            match a {
                Arg::Op(op) => {
                    let resolved = match op {
                        OpRef::Local(ls) => caller_env.ops.get(ls)?.clone(),
                        other => other.clone(),
                    };
                    callee.ops.insert(slot, resolved);
                }
                Arg::Val(e, false) => {
                    let ue = self.unwrap(e);
                    if let Node::Tuple(elems) = &**ue {
                        callee.slots.insert(slot, Rc::new(SlotBind::TupleLit(elems.to_vec(), Box::new(caller_env.clone()))));
                    } else if matches!(&**ue, Node::Const(_) | Node::Local(_) | Node::Var(_)) || self.eval_const(ue).is_some() {
                        callee.slots.insert(slot, Rc::new(SlotBind::Expr(e.clone(), Box::new(caller_env.clone()))));
                    } else if let Some(fe) = self.compile_expr(e, caller_env, None) {
                        let l = self.alloc_local()?;
                        eager.push((l, fe));
                        callee.slots.insert(slot, Rc::new(SlotBind::Local(l)));
                    } else {
                        callee.slots.insert(slot, Rc::new(SlotBind::Expr(e.clone(), Box::new(caller_env.clone()))));
                    }
                }
                Arg::Val(e, true) | Arg::State(e, _) | Arg::ValClosed(e) => {
                    callee.slots.insert(slot, Rc::new(SlotBind::Expr(e.clone(), Box::new(caller_env.clone()))));
                }
            }
        }
        Some((body, callee, eager))
    }

    fn compile_range_pred(&mut self, ex: &Ex, hint_base: Option<u16>) -> Option<RangePred> {
        let ex = self.unwrap(ex);
        if let Some(v) = self.eval_const(ex) {
            match &v {
                Value::Interval(lo, hi) => return Some(RangePred::IntRange(*lo, *hi)),
                Value::Subset(inner) => {
                    if let Some(bid) = hint_base {
                        let elems = inner.enumerate().ok()?;
                        let b = &self.schema.bases[bid as usize];
                        let mut allowed = 0u64;
                        for e in elems.iter() {
                            let w = FlatWord::from_scalar(e)?;
                            allowed |= 1u64 << b.bit_of(w)?;
                        }
                        return Some(RangePred::BitSet { base_id: bid, allowed_mask: allowed, non_empty: false });
                    }
                }
                Value::Set(s) => {
                    if s.len() == 2 && matches!((&s[0], &s[1]), (Value::Bool(false), Value::Bool(true))) {
                        return Some(RangePred::Bool);
                    }
                    if let Some(words) = s.iter().map(FlatWord::from_scalar).collect::<Option<Vec<_>>>() {
                        return Some(RangePred::ConstSet(words.into_boxed_slice()));
                    }
                    if let Some(bid) = hint_base {
                        let b = &self.schema.bases[bid as usize];
                        if let Some(words) = s.iter().map(|e| b.encode_set(bid, e)).collect::<Option<Vec<_>>>() {
                            return Some(RangePred::ConstSet(words.into_boxed_slice()));
                        }
                    }
                    return None;
                }
                _ => {}
            }
        }
        let ex = if let Node::Fold(inner, _) = &**ex { self.unwrap(inner) } else { ex };
        match &**ex {
            Node::Call(d, args) if args.is_empty() && d.native.get().is_some() => {
                let o = d.src.original();
                match (&*o.module, &*o.name) {
                    ("Integers", "Int") => Some(RangePred::Int),
                    ("Naturals", "Nat") => Some(RangePred::Nat),
                    _ => None,
                }
            }
            Node::Bi(B::Subset, es) if es.len() == 1 => {
                let bid = hint_base?;
                let (words, _) = self.const_to_set_words(&es[0])?;
                let b = &self.schema.bases[bid as usize];
                let mut allowed = 0u64;
                for w in words {
                    allowed |= 1u64 << b.bit_of(w)?;
                }
                Some(RangePred::BitSet { base_id: bid, allowed_mask: allowed, non_empty: false })
            }
            Node::Bi(B::SetMinus, es) if es.len() == 2 => {
                let RangePred::BitSet { base_id, allowed_mask, non_empty } = self.compile_range_pred(&es[0], hint_base)? else {
                    return None;
                };
                let rhs = self.unwrap(&es[1]);
                let v = self.eval_const(rhs)?;
                let elems = v.enumerate().ok()?;
                if elems.len() == 1 {
                    if let Ok(inner) = elems[0].enumerate() {
                        if inner.is_empty() {
                            return Some(RangePred::BitSet { base_id, allowed_mask, non_empty: true });
                        }
                    }
                }
                let _ = non_empty;
                None
            }
            _ => None,
        }
    }

    fn resolve_var_index(&self, ex: &Ex, env: &CompileEnv) -> Option<(usize, bool)> {
        self.resolve_var_index_d(ex, env, 0)
    }

    fn resolve_var_index_d(&self, ex: &Ex, env: &CompileEnv, depth: u32) -> Option<(usize, bool)> {
        if depth > 32 {
            return None;
        }
        let ex = self.unwrap(ex);
        match &**ex {
            Node::Var(i) => Some((*i as usize, false)),
            Node::PrimedVar(i, _) => Some((*i as usize, true)),
            Node::Local(s) => match env.slots.get(s).map(|b| &**b) {
                Some(SlotBind::Expr(inner, ienv)) => self.resolve_var_index_d(inner, ienv, depth + 1),
                _ => None,
            },
            Node::Prime(inner) => {
                let (v, p) = self.resolve_var_index_d(inner, env, depth + 1)?;
                if p {
                    None
                } else {
                    Some((v, true))
                }
            }
            _ => None,
        }
    }

    fn compile_expr(&mut self, ex: &Ex, env: &CompileEnv, bset_hint: Option<u16>) -> Option<FExpr> {
        let ex = self.unwrap(ex);
        if let Some(v) = self.eval_const(ex) {
            if let Some(w) = FlatWord::from_scalar(&v) {
                return Some(FExpr::Const(w));
            }
            if let Some(bid) = bset_hint {
                if let Ok(elems) = v.enumerate() {
                    if !matches!(v, Value::Interval(lo, hi) if lo <= hi) {
                        if let Some(w) = self.find_bset_for_values(&elems, Some(bid)) {
                            return Some(FExpr::Const(w));
                        }
                    }
                }
            }
            return None;
        }
        match &**ex {
            Node::Local(s) => match env.slots.get(s).map(|b| &**b)? {
                SlotBind::Local(l) => Some(FExpr::Local(*l)),
                SlotBind::Expr(inner, ienv) => self.compile_expr(inner, ienv, bset_hint),
                SlotBind::TupleLit(..) => None,
            },
            Node::Var(i) => {
                let lay = &self.schema.vars[*i as usize];
                match lay.kind {
                    VarKind::Scalar | VarKind::BitSet(_) => Some(FExpr::VarSlot { slot: lay.offset, var: *i as u8, primed: false }),
                    _ => None,
                }
            }
            Node::PrimedVar(i, _) => {
                let lay = &self.schema.vars[*i as usize];
                match lay.kind {
                    VarKind::Scalar | VarKind::BitSet(_) => Some(FExpr::VarSlot { slot: lay.offset, var: *i as u8, primed: true }),
                    _ => None,
                }
            }
            Node::Prime(inner) => {
                let (v, p) = self.resolve_var_index(inner, env)?;
                if p {
                    return None;
                }
                let lay = &self.schema.vars[v];
                match lay.kind {
                    VarKind::Scalar | VarKind::BitSet(_) => Some(FExpr::VarSlot { slot: lay.offset, var: v as u8, primed: true }),
                    _ => None,
                }
            }
            Node::FcnApply(f, a) => {
                let uf = self.unwrap(f);
                // Beta-reduction of tuple literal indexing: `<<a, b>>[1]`
                if let Node::Local(s) = &**uf {
                    let lit = match env.slots.get(s).map(|b| &**b) {
                        Some(SlotBind::TupleLit(elems, tenv)) => Some((elems.clone(), (**tenv).clone())),
                        _ => None,
                    };
                    if let Some((elems, tenv)) = lit {
                        let idx = match self.compile_expr(a, env, None)? {
                            FExpr::Const(w) if w.tag() == TAG_INT => w.as_int(),
                            _ => return None,
                        };
                        if idx >= 1 && (idx as usize) <= elems.len() {
                            return self.compile_expr(&elems[idx as usize - 1], &tenv, bset_hint);
                        }
                        return None;
                    }
                }
                if let Node::Tuple(elems) = &**uf {
                    let idx = match self.compile_expr(a, env, None)? {
                        FExpr::Const(w) if w.tag() == TAG_INT => w.as_int(),
                        _ => return None,
                    };
                    if idx >= 1 && (idx as usize) <= elems.len() {
                        return self.compile_expr(&elems[idx as usize - 1], env, bset_hint);
                    }
                    return None;
                }
                // 2D function indexing: `v[i][j]`
                if let Node::FcnApply(f1, a1) = &**uf {
                    let (var, primed) = self.resolve_var_index(f1, env)?;
                    let info = match &self.schema.vars[var] {
                        VarLayout { offset, kind: VarKind::Fcn2D { dom1, dom2, .. }, .. } => Some((*offset, dom1.clone(), dom2.clone())),
                        _ => None,
                    };
                    if let Some((offset, dom1, dom2)) = info {
                        let idx1 = self.compile_expr(a1, env, None)?;
                        let idx2 = self.compile_expr(a, env, None)?;
                        let stride = dom2.len() as u16;
                        let d1 = self.add_dom(dom1);
                        let d2 = self.add_dom(dom2);
                        return Some(FExpr::FcnIdx2 {
                            offset,
                            dom1_idx: d1,
                            dom2_idx: d2,
                            stride,
                            var: var as u8,
                            primed,
                            idx1: Box::new(idx1),
                            idx2: Box::new(idx2),
                        });
                    }
                    return None;
                }
                // 1D function indexing: `v[i]`
                let (var, primed) = self.resolve_var_index(uf, env)?;
                let (offset, dom) = match &self.schema.vars[var] {
                    VarLayout { offset, kind: VarKind::Fcn1D { dom, .. }, .. } => (*offset, dom.clone()),
                    _ => return None,
                };
                let idx = self.compile_expr(a, env, None)?;
                if let FExpr::Const(k) = &idx {
                    if let Some(pos) = dom.lookup(*k) {
                        return Some(FExpr::VarSlot { slot: offset + pos as u16, var: var as u8, primed });
                    }
                }
                let dom_idx = self.add_dom(dom);
                Some(FExpr::FcnIdx1 { offset, dom_idx, var: var as u8, primed, idx: Box::new(idx) })
            }
            Node::Record(r, field) => {
                let (var, primed) = self.resolve_var_index(r, env)?;
                let lay = &self.schema.vars[var];
                let VarKind::Fcn1D { dom, .. } = &lay.kind else { return None };
                let pos = dom.lookup(FlatWord::pack_str(*field))?;
                Some(FExpr::VarSlot { slot: lay.offset + pos as u16, var: var as u8, primed })
            }
            Node::Arith(op, a, b, _) => {
                if *op == ArithOp::DotDot {
                    return None;
                }
                let x = self.compile_expr(a, env, None)?;
                let y = self.compile_expr(b, env, None)?;
                if let (FExpr::Const(wx), FExpr::Const(wy)) = (&x, &y) {
                    if wx.tag() == TAG_INT && wy.tag() == TAG_INT {
                        let (p, q) = (wx.as_int(), wy.as_int());
                        let folded = match op {
                            ArithOp::Plus => p.checked_add(q).map(FlatWord::pack_int),
                            ArithOp::Minus => p.checked_sub(q).map(FlatWord::pack_int),
                            ArithOp::Times => p.checked_mul(q).map(FlatWord::pack_int),
                            _ => None,
                        };
                        if let Some(w) = folded {
                            return Some(FExpr::Const(w));
                        }
                    }
                }
                Some(FExpr::Arith(*op, Box::new(x), Box::new(y)))
            }
            Node::Not(x) => Some(FExpr::Not(Box::new(self.compile_expr(x, env, None)?))),
            Node::And(es) => {
                let mut out = Vec::with_capacity(es.len());
                for x in es.iter() {
                    out.push(self.compile_expr(x, env, None)?);
                }
                Some(FExpr::And(out.into_boxed_slice()))
            }
            Node::Or(es) => {
                let mut out = Vec::with_capacity(es.len());
                for x in es.iter() {
                    out.push(self.compile_expr(x, env, None)?);
                }
                Some(FExpr::Or(out.into_boxed_slice()))
            }
            Node::Implies(a, b) => Some(FExpr::Implies(Box::new(self.compile_expr(a, env, None)?), Box::new(self.compile_expr(b, env, None)?))),
            Node::Equiv(a, b) => Some(FExpr::Equiv(Box::new(self.compile_expr(a, env, None)?), Box::new(self.compile_expr(b, env, None)?))),
            Node::Eq(a, b) | Node::Neq(a, b) => {
                let neg = matches!(&**ex, Node::Neq(..));
                let ua = self.unwrap(a);
                let ub = self.unwrap(b);
                let a_empty = matches!(&**ua, Node::SetEnum(items) if items.is_empty())
                    || self.eval_const(ua).and_then(|v| v.enumerate().ok()).map_or(false, |e| e.is_empty());
                let b_empty = matches!(&**ub, Node::SetEnum(items) if items.is_empty())
                    || self.eval_const(ub).and_then(|v| v.enumerate().ok()).map_or(false, |e| e.is_empty());
                let sub_side = if b_empty {
                    if let Node::SubsetOf(sub) = &**ua { Some(sub) } else { None }
                } else if a_empty {
                    if let Node::SubsetOf(sub) = &**ub { Some(sub) } else { None }
                } else {
                    None
                };
                if let Some(sub) = sub_side {
                    if !sub.bound.tuple && sub.bound.nvars == 1 {
                        let dom = self.compile_dom(&sub.bound.set, env)?;
                        let local = self.alloc_local()?;
                        let mut inner_env = env.clone();
                        inner_env.slots.insert(sub.bound.slot, Rc::new(SlotBind::Local(local)));
                        let pred = self.compile_expr(&sub.pred, &inner_env, None)?;
                        return Some(if neg {
                            FExpr::Exists { local, dom, body: Box::new(pred) }
                        } else {
                            FExpr::Forall { local, dom, body: Box::new(FExpr::Not(Box::new(pred))) }
                        });
                    }
                }
                let hint = bset_hint.or_else(|| self.infer_bset_expr(a, env)).or_else(|| self.infer_bset_expr(b, env));
                let x = if let Some(bid) = hint { self.compile_bset_expr(a, env, bid)? } else { self.compile_expr(a, env, None)? };
                let y = if let Some(bid) = hint { self.compile_bset_expr(b, env, bid)? } else { self.compile_expr(b, env, None)? };
                Some(if neg { FExpr::Neq(Box::new(x), Box::new(y)) } else { FExpr::Eq(Box::new(x), Box::new(y)) })
            }
            Node::If(c, t, f) => {
                let c = self.compile_expr(c, env, None)?;
                let t = self.compile_expr(t, env, bset_hint)?;
                let f = self.compile_expr(f, env, bset_hint)?;
                Some(FExpr::If(Box::new(c), Box::new(t), Box::new(f)))
            }
            Node::In(l, r) | Node::NotIn(l, r) => {
                let neg = matches!(&**ex, Node::NotIn(..));
                let expr = self.compile_in(l, r, env)?;
                Some(if neg { FExpr::Not(Box::new(expr)) } else { expr })
            }
            Node::SetEnum(_) | Node::Bi(B::Union | B::Intersect | B::SetMinus, _) => {
                let bid = bset_hint.or_else(|| self.infer_bset_expr(ex, env))?;
                self.compile_bset_expr(ex, env, bid)
            }
            Node::Forall(bs, body) | Node::Exists(bs, body) => {
                let is_forall = matches!(&**ex, Node::Forall(..));
                let mut cur_env = env.clone();
                let mut groups = Vec::new();
                for b in bs.iter() {
                    if b.tuple {
                        return None;
                    }
                    let dom = self.compile_dom(&b.set, &cur_env)?;
                    let mut locals = Vec::new();
                    for j in 0..b.nvars.max(1) {
                        let l = self.alloc_local()?;
                        cur_env.slots.insert(b.slot + j, Rc::new(SlotBind::Local(l)));
                        locals.push(l);
                    }
                    groups.push((dom, locals));
                }
                let mut acc = self.compile_expr(body, &cur_env, None)?;
                for (dom, locals) in groups.into_iter().rev() {
                    for l in locals.into_iter().rev() {
                        acc = if is_forall {
                            FExpr::Forall { local: l, dom: dom.clone(), body: Box::new(acc) }
                        } else {
                            FExpr::Exists { local: l, dom: dom.clone(), body: Box::new(acc) }
                        };
                    }
                }
                Some(acc)
            }
            Node::InlineCall { assigns, body } => {
                let mut inner = env.clone();
                let mut eager = Vec::new();
                for (slot, a) in assigns.iter() {
                    match a {
                        Arg::Op(op) => {
                            inner.ops.insert(*slot, op.clone());
                        }
                        Arg::Val(e, false) => {
                            let ue = self.unwrap(e);
                            if let Node::Tuple(elems) = &**ue {
                                inner.slots.insert(*slot, Rc::new(SlotBind::TupleLit(elems.to_vec(), Box::new(env.clone()))));
                            } else if matches!(&**ue, Node::Const(_) | Node::Local(_) | Node::Var(_)) || self.eval_const(ue).is_some() {
                                inner.slots.insert(*slot, Rc::new(SlotBind::Expr(e.clone(), Box::new(env.clone()))));
                            } else {
                                let l = self.alloc_local()?;
                                eager.push((l, self.compile_expr(e, env, None)?));
                                inner.slots.insert(*slot, Rc::new(SlotBind::Local(l)));
                            }
                        }
                        Arg::Val(e, true) | Arg::State(e, _) | Arg::ValClosed(e) => {
                            inner.slots.insert(*slot, Rc::new(SlotBind::Expr(e.clone(), Box::new(env.clone()))));
                        }
                    }
                }
                let mut res = self.compile_expr(body, &inner, bset_hint)?;
                for (l, v) in eager.into_iter().rev() {
                    res = FExpr::LetLocal { local: l, val: Box::new(v), body: Box::new(res) };
                }
                Some(res)
            }
            Node::Call(d, args) => {
                if let Some(_nf) = d.native.get() {
                    let o = d.src.original();
                    if &*o.module == "Integers" && &*o.name == "-." && args.len() == 1 {
                        if let Arg::Val(x, _) = &args[0] {
                            let fx = self.compile_expr(x, env, None)?;
                            return Some(FExpr::Arith(ArithOp::Minus, Box::new(FExpr::Const(FlatWord::pack_int(0))), Box::new(fx)));
                        }
                    }
                    if &*o.module == "FiniteSets" && &*o.name == "Cardinality" && args.len() == 1 {
                        if let Arg::Val(x, _) = &args[0] {
                            let ux = self.unwrap(x);
                            if let Node::SubsetOf(sub) = &**ux {
                                if !sub.bound.tuple && sub.bound.nvars == 1 {
                                    let dom = self.compile_dom(&sub.bound.set, env)?;
                                    let local = self.alloc_local()?;
                                    let mut inner_env = env.clone();
                                    inner_env.slots.insert(sub.bound.slot, Rc::new(SlotBind::Local(local)));
                                    let pred = self.compile_expr(&sub.pred, &inner_env, None)?;
                                    return Some(FExpr::FilterCard { local, dom, pred: Box::new(pred) });
                                }
                            }
                            let bid = self.infer_bset_expr(x, env)?;
                            let fx = self.compile_bset_expr(x, env, bid)?;
                            return Some(FExpr::BitSetCard(Box::new(fx)));
                        }
                    }
                    if &*o.module == "Functions" && &*o.name == "FoldFunctionOnSet" && args.len() == 4 {
                        return self.compile_fold_sum(args, env);
                    }
                    return None;
                }
                if d.is_fcn || d.body.borrow().is_none() {
                    return None;
                }
                let (body, callee_env, eager) = self.inline_call_env(d, args, env)?;
                let mut res = self.with_call(d.id, |this| this.compile_expr(&body, &callee_env, bset_hint))?;
                for (l, v) in eager.into_iter().rev() {
                    res = FExpr::LetLocal { local: l, val: Box::new(v), body: Box::new(res) };
                }
                Some(res)
            }
            Node::LetScope(_, body) => self.compile_expr(body, env, bset_hint),
            _ => None,
        }
    }

    fn compile_fold_sum(&mut self, args: &[Arg], env: &CompileEnv) -> Option<FExpr> {
        let Arg::Op(op) = &args[0] else { return None };
        let OpRef::Def(plus_d) = op else { return None };
        let po = plus_d.src.original();
        if !matches!(&*po.module, "Naturals" | "Integers") || &*po.name != "+" {
            return None;
        }
        let (Arg::Val(init_e, _), Arg::Val(fcn_e, _), Arg::Val(set_e, _)) = (&args[1], &args[2], &args[3]) else {
            return None;
        };
        match self.compile_expr(init_e, env, None)? {
            FExpr::Const(w) if w == FlatWord::pack_int(0) => {}
            _ => return None,
        }
        let (var, primed) = self.resolve_var_index(fcn_e, env)?;
        if primed {
            return None;
        }
        let lay_offset;
        let dom_c;
        {
            let lay = &self.schema.vars[var];
            let VarKind::Fcn1D { dom, elem: ElemKind::Scalar, .. } = &lay.kind else { return None };
            lay_offset = lay.offset;
            dom_c = dom.clone();
        }
        let dom_idx = self.add_dom(dom_c);
        let over = self.compile_dom(set_e, env)?;
        Some(FExpr::FoldSum { offset: lay_offset, dom_idx, over })
    }

    fn compile_in(&mut self, l: &Ex, r: &Ex, env: &CompileEnv) -> Option<FExpr> {
        let ul = self.unwrap(l);
        let ur = self.unwrap(r);
        let ur = if let Node::Fold(inner, _) = &**ur { self.unwrap(inner) } else { ur };
        if let Node::Call(d, args) = &**ur {
            if args.is_empty() && d.native.get().is_none() && !d.is_fcn {
                if let Some(body) = d.body.borrow().as_ref().cloned() {
                    return self.with_call(d.id, |this| this.compile_in(l, &body, env));
                }
            }
        }
        // Fast TypeOK check: `var \in [D -> R]`
        if let Node::SetOfFcns(dom_ex, rng_ex) = &**ur {
            if let Some((var, false)) = self.resolve_var_index(ul, env) {
                let info = match &self.schema.vars[var] {
                    VarLayout { offset, width, kind: VarKind::Fcn1D { dom, elem, .. } } => Some((*offset, *width, dom.clone(), *elem)),
                    _ => None,
                };
                if let Some((offset, width, dom, elem)) = info {
                    let dom_elems: Vec<Value> = if let Some(dom_val) = self.eval_const(dom_ex) {
                        dom_val.enumerate().ok()?.to_vec()
                    } else {
                        match self.compile_dom(dom_ex, env)? {
                            FDom::IntRange { lo, hi } => {
                                if hi < lo { Vec::new() } else { (lo..=hi).map(Value::Int).collect() }
                            }
                            FDom::ConstList(words) => words.iter().map(|w| w.to_scalar_value()).collect(),
                            _ => return None,
                        }
                    };
                    let is_tuple = matches!(dom, DomSpec::Tuple1(_));
                    let cand_dom = DomSpec::from_value_dom(&dom_elems, is_tuple)?;
                    if cand_dom == dom {
                        let hint = match elem {
                            ElemKind::Scalar => None,
                            ElemKind::BitSet(b) => Some(b),
                        };
                        let pred = self.compile_range_pred(rng_ex, hint)?;
                        return Some(FExpr::AllInRange { offset, len: width, pred });
                    }
                }
            }
        }
        // Fast TypeOK check: `var \in [f1: S1, f2: S2, ...]`
        if let Node::SetOfRcds(fields) = &**ur {
            if let Some((var, false)) = self.resolve_var_index(ul, env) {
                let info = match &self.schema.vars[var] {
                    VarLayout { offset, kind: VarKind::Fcn1D { dom: DomSpec::StrDom { ids, .. }, elem, .. }, .. } => {
                        Some((*offset, ids.clone(), *elem))
                    }
                    _ => None,
                };
                if let Some((offset, ids, elem)) = info {
                    if fields.len() == ids.len() {
                        let hint = match elem {
                            ElemKind::Scalar => None,
                            ElemKind::BitSet(b) => Some(b),
                        };
                        let mut fpreds = Vec::with_capacity(fields.len());
                        let mut seen = vec![false; ids.len()];
                        for (fid, rex) in fields.iter() {
                            let pos = ids.iter().position(|x| x == fid)?;
                            seen[pos] = true;
                            let pred = self.compile_range_pred(rex, hint)?;
                            fpreds.push((offset + pos as u16, pred));
                        }
                        if seen.into_iter().all(|b| b) {
                            return Some(FExpr::RcdFieldsCheck { offset, fields: fpreds.into_boxed_slice() });
                        }
                    }
                }
            }
        }
        if let Some(pred) = self.compile_range_pred(ur, None) {
            let x = self.compile_expr(ul, env, None)?;
            return Some(FExpr::InRange(Box::new(x), pred));
        }
        let dom = self.compile_dom(ur, env)?;
        let x = self.compile_expr(ul, env, None)?;
        Some(FExpr::In(Box::new(x), Box::new(dom)))
    }

    fn compile_action(&mut self, ex: &Ex, env: &CompileEnv) -> Option<FAct> {
        let ex = self.unwrap(ex);
        match &**ex {
            Node::And(items) => {
                let mut out = Vec::with_capacity(items.len());
                for it in items.iter() {
                    let a = self.compile_action(it, env)?;
                    if !matches!(a, FAct::Guard(FExpr::Const(w)) if w == FlatWord::pack_bool(true)) {
                        out.push(a);
                    }
                }
                if out.len() == 1 {
                    Some(out.pop().unwrap())
                } else {
                    Some(FAct::Seq(out.into_boxed_slice()))
                }
            }
            Node::Or(items) => {
                let mut out = Vec::with_capacity(items.len());
                self.flatten_or(items, env, &mut out)?;
                if out.len() >= 2 {
                    if let Some(sw) = try_build_switch(&out) {
                        return Some(sw);
                    }
                }
                if out.len() == 1 {
                    Some(out.pop().unwrap())
                } else {
                    Some(FAct::Choice(out.into_boxed_slice()))
                }
            }
            Node::Exists(bs, body) => {
                let mut cur_env = env.clone();
                let mut groups = Vec::new();
                for b in bs.iter() {
                    if b.tuple {
                        return None;
                    }
                    let dom = self.compile_dom(&b.set, &cur_env)?;
                    let mut locals = Vec::new();
                    for j in 0..b.nvars.max(1) {
                        let l = self.alloc_local()?;
                        cur_env.slots.insert(b.slot + j, Rc::new(SlotBind::Local(l)));
                        locals.push(l);
                    }
                    groups.push((dom, locals));
                }
                let mut acc = self.compile_action(body, &cur_env)?;
                for (dom, locals) in groups.into_iter().rev() {
                    for l in locals.into_iter().rev() {
                        acc = FAct::Exists { local: l, dom: dom.clone(), body: Box::new(acc) };
                    }
                }
                Some(acc)
            }
            Node::If(c, t, f) => {
                let fc = self.compile_expr(c, env, None)?;
                let ft = self.compile_action(t, env)?;
                let ff = self.compile_action(f, env)?;
                Some(FAct::If(fc, Box::new(ft), Box::new(ff)))
            }
            Node::Unchanged(inner) => {
                let mut mask = 0u64;
                if self.collect_unchanged_mask(inner, env, &mut mask) {
                    Some(FAct::Unchanged(mask))
                } else {
                    None
                }
            }
            Node::Eq(l, r) => {
                if let Some((var, true)) = self.resolve_var_index(l, env) {
                    return self.compile_primed_assign(var, r, env);
                }
                if self.resolve_var_index(r, env).map_or(false, |(_, p)| p) {
                    return None;
                }
                Some(FAct::Guard(self.compile_expr(ex, env, None)?))
            }
            Node::In(l, _) => {
                if self.resolve_var_index(l, env).map_or(false, |(_, p)| p) {
                    return None;
                }
                Some(FAct::Guard(self.compile_expr(ex, env, None)?))
            }
            Node::InlineCall { assigns, body } => {
                let mut inner = env.clone();
                let mut eager = Vec::new();
                for (slot, a) in assigns.iter() {
                    match a {
                        Arg::Op(op) => {
                            inner.ops.insert(*slot, op.clone());
                        }
                        Arg::Val(e, false) => {
                            let ue = self.unwrap(e);
                            if let Node::Tuple(elems) = &**ue {
                                inner.slots.insert(*slot, Rc::new(SlotBind::TupleLit(elems.to_vec(), Box::new(env.clone()))));
                            } else if matches!(&**ue, Node::Const(_) | Node::Local(_) | Node::Var(_)) || self.eval_const(ue).is_some() {
                                inner.slots.insert(*slot, Rc::new(SlotBind::Expr(e.clone(), Box::new(env.clone()))));
                            } else {
                                let l = self.alloc_local()?;
                                eager.push((l, self.compile_expr(e, env, None)?));
                                inner.slots.insert(*slot, Rc::new(SlotBind::Local(l)));
                            }
                        }
                        Arg::Val(e, true) | Arg::State(e, _) | Arg::ValClosed(e) => {
                            inner.slots.insert(*slot, Rc::new(SlotBind::Expr(e.clone(), Box::new(env.clone()))));
                        }
                    }
                }
                let mut res = self.compile_action(body, &inner)?;
                for (l, v) in eager.into_iter().rev() {
                    res = FAct::LetLocal { local: l, val: v, body: Box::new(res) };
                }
                Some(res)
            }
            Node::Call(d, args) => {
                if d.native.get().is_none() && d.body.borrow().is_some() && !d.is_fcn {
                    let (body, callee_env, eager) = self.inline_call_env(d, args, env)?;
                    let mut res = self.with_call(d.id, |this| this.compile_action(&body, &callee_env))?;
                    for (l, v) in eager.into_iter().rev() {
                        res = FAct::LetLocal { local: l, val: v, body: Box::new(res) };
                    }
                    Some(res)
                } else {
                    Some(FAct::Guard(self.compile_expr(ex, env, None)?))
                }
            }
            Node::LetScope(_, body) => self.compile_action(body, env),
            _ => Some(FAct::Guard(self.compile_expr(ex, env, None)?)),
        }
    }

    fn flatten_or(&mut self, items: &[Ex], env: &CompileEnv, out: &mut Vec<FAct>) -> Option<()> {
        for it in items {
            let uit = self.unwrap(it);
            if let Node::Or(sub) = &**uit {
                self.flatten_or(sub, env, out)?;
            } else {
                out.push(self.compile_action(uit, env)?);
            }
        }
        Some(())
    }

    fn collect_unchanged_mask(&self, ex: &Ex, env: &CompileEnv, mask: &mut u64) -> bool {
        self.collect_unchanged_mask_d(ex, env, mask, 0)
    }

    fn collect_unchanged_mask_d(&self, ex: &Ex, env: &CompileEnv, mask: &mut u64, depth: u32) -> bool {
        if depth > 32 {
            return false;
        }
        let ex = self.unwrap(ex);
        match &**ex {
            Node::Var(i) => {
                *mask |= 1u64 << *i;
                true
            }
            Node::Tuple(es) => es.iter().all(|e| self.collect_unchanged_mask_d(e, env, mask, depth + 1)),
            Node::Call(d, args) if args.is_empty() && d.native.get().is_none() => match d.body.borrow().as_ref() {
                Some(b) => self.collect_unchanged_mask_d(b, env, mask, depth + 1),
                None => false,
            },
            Node::Local(s) => match env.slots.get(s).map(|b| &**b) {
                Some(SlotBind::Expr(inner, ienv)) => self.collect_unchanged_mask_d(inner, ienv, mask, depth + 1),
                _ => false,
            },
            _ => false,
        }
    }

    fn compile_primed_assign(&mut self, var: usize, rhs: &Ex, env: &CompileEnv) -> Option<FAct> {
        let ur = self.unwrap(rhs);
        // `x' = x`
        if let Some((rv, false)) = self.resolve_var_index(ur, env) {
            if rv == var {
                return Some(FAct::Unchanged(1u64 << var));
            }
        }
        let lay = self.schema.vars[var].clone();
        match &lay.kind {
            VarKind::Scalar => {
                let val = self.compile_expr(ur, env, None)?;
                Some(FAct::AssignScalar { var: var as u8, offset: lay.offset, val, expect_bset: None })
            }
            VarKind::BitSet(bid) => {
                let val = self.compile_bset_expr(ur, env, *bid)?;
                Some(FAct::AssignScalar { var: var as u8, offset: lay.offset, val, expect_bset: Some(*bid) })
            }
            VarKind::Fcn1D { dom, elem, .. } => {
                if let Node::RcdCons(rc) = &**ur {
                    let DomSpec::StrDom { ids, .. } = dom else { return None };
                    if rc.fields.len() != ids.len() {
                        return None;
                    }
                    let mut ordered = vec![None; ids.len()];
                    let hint = match elem {
                        ElemKind::Scalar => None,
                        ElemKind::BitSet(b) => Some(*b),
                    };
                    for (i, (_, fx)) in rc.fields.iter().enumerate() {
                        let pos = rc.pos[i];
                        let fe = if let Some(bid) = hint {
                            self.compile_bset_expr(fx, env, bid)?
                        } else {
                            self.compile_expr(fx, env, None)?
                        };
                        ordered[pos] = Some(fe);
                    }
                    let fields: Vec<FExpr> = ordered.into_iter().collect::<Option<_>>()?;
                    let expect_bsets = vec![hint; fields.len()].into_boxed_slice();
                    return Some(FAct::AssignRecord {
                        var: var as u8,
                        offset: lay.offset,
                        fields: fields.into_boxed_slice(),
                        expect_bsets,
                    });
                }
                if let Node::Except(en) = &**ur {
                    let (fv, false) = self.resolve_var_index(&en.f, env)? else { return None };
                    if fv != var || en.specs.len() != 1 || en.specs[0].path.len() != 1 {
                        return None;
                    }
                    let sp = &en.specs[0];
                    let idx = match &sp.path[0] {
                        PathIr::Field(id) => FExpr::Const(FlatWord::pack_str(*id)),
                        PathIr::Index(ix) => self.compile_expr(ix, env, None)?,
                    };
                    let mut val_env = env.clone();
                    let at_local = if sp.at_used {
                        let l = self.alloc_local()?;
                        val_env.slots.insert(sp.at_slot, Rc::new(SlotBind::Local(l)));
                        Some(l)
                    } else {
                        None
                    };
                    let expect_bset = match elem {
                        ElemKind::Scalar => None,
                        ElemKind::BitSet(b) => Some(*b),
                    };
                    let val = if let Some(bid) = expect_bset {
                        self.compile_bset_expr(&sp.val, &val_env, bid)?
                    } else {
                        self.compile_expr(&sp.val, &val_env, None)?
                    };
                    let dom_idx = self.add_dom(dom.clone());
                    return Some(FAct::AssignExcept1 {
                        var: var as u8,
                        offset: lay.offset,
                        dom_idx,
                        idx,
                        val,
                        at_local,
                        expect_bset,
                    });
                }
                None
            }
            VarKind::Fcn2D { dom1, dom2, elem, .. } => {
                if let Node::Except(en) = &**ur {
                    let (fv, false) = self.resolve_var_index(&en.f, env)? else { return None };
                    if fv != var || en.specs.len() != 1 || en.specs[0].path.len() != 2 {
                        return None;
                    }
                    let sp = &en.specs[0];
                    let idx1 = match &sp.path[0] {
                        PathIr::Field(id) => FExpr::Const(FlatWord::pack_str(*id)),
                        PathIr::Index(ix) => self.compile_expr(ix, env, None)?,
                    };
                    let idx2 = match &sp.path[1] {
                        PathIr::Field(id) => FExpr::Const(FlatWord::pack_str(*id)),
                        PathIr::Index(ix) => self.compile_expr(ix, env, None)?,
                    };
                    let mut val_env = env.clone();
                    let at_local = if sp.at_used {
                        let l = self.alloc_local()?;
                        val_env.slots.insert(sp.at_slot, Rc::new(SlotBind::Local(l)));
                        Some(l)
                    } else {
                        None
                    };
                    let expect_bset = match elem {
                        ElemKind::Scalar => None,
                        ElemKind::BitSet(b) => Some(*b),
                    };
                    let val = if let Some(bid) = expect_bset {
                        self.compile_bset_expr(&sp.val, &val_env, bid)?
                    } else {
                        self.compile_expr(&sp.val, &val_env, None)?
                    };
                    let d1 = self.add_dom(dom1.clone());
                    let d2 = self.add_dom(dom2.clone());
                    return Some(FAct::AssignExcept2 {
                        var: var as u8,
                        offset: lay.offset,
                        dom1_idx: d1,
                        dom2_idx: d2,
                        stride: dom2.len() as u16,
                        idx1,
                        idx2,
                        val,
                        at_local,
                        expect_bset,
                    });
                }
                None
            }
        }
    }

    fn split_conjuncts(&mut self, ex: &Ex, env: &CompileEnv, out: &mut Vec<FlatConj>) -> Option<()> {
        let ex = self.unwrap(ex);
        match &**ex {
            Node::And(items) => {
                for it in items.iter() {
                    self.split_conjuncts(it, env, out)?;
                }
                Some(())
            }
            Node::Call(d, args) if args.is_empty() && d.native.get().is_none() && d.body.borrow().is_some() => {
                let body = d.body.borrow().as_ref()?.clone();
                self.with_call(d.id, |this| this.split_conjuncts(&body, env, out))
            }
            _ => {
                let fe = self.compile_expr(ex, env, None)?;
                let var_mask = expr_var_mask(&fe);
                out.push(FlatConj { expr: fe, var_mask });
                Some(())
            }
        }
    }
}

fn try_build_switch(acts: &[FAct]) -> Option<FAct> {
    let mut discr: Option<&FExpr> = None;
    let mut arms = Vec::with_capacity(acts.len());
    for a in acts {
        let FAct::Seq(seq) = a else { return None };
        let Some(FAct::Guard(FExpr::Eq(lhs, rhs))) = seq.first() else { return None };
        let FExpr::Const(c) = &**rhs else { return None };
        if !matches!(c.tag(), TAG_BOOL | TAG_INT | TAG_STR | TAG_MODEL) {
            return None;
        }
        match discr {
            None => discr = Some(lhs),
            Some(d) => {
                if !same_fexpr(d, lhs) {
                    return None;
                }
            }
        }
        // Only build a 1-to-1 jump table if all constant keys are distinct
        if arms.iter().any(|(k, _): &(FlatWord, _)| *k == *c) {
            return None;
        }
        let rest = if seq.len() == 2 {
            seq[1].clone()
        } else {
            FAct::Seq(seq[1..].to_vec().into_boxed_slice())
        };
        arms.push((*c, rest));
    }
    Some(FAct::Switch { discr: discr?.clone(), arms: arms.into_boxed_slice() })
}

fn same_fexpr(a: &FExpr, b: &FExpr) -> bool {
    match (a, b) {
        (FExpr::Const(x), FExpr::Const(y)) => x == y,
        (FExpr::Local(x), FExpr::Local(y)) => x == y,
        (FExpr::VarSlot { slot: s1, var: v1, primed: p1 }, FExpr::VarSlot { slot: s2, var: v2, primed: p2 }) => {
            s1 == s2 && v1 == v2 && p1 == p2
        }
        (
            FExpr::FcnIdx1 { offset: o1, dom_idx: d1, var: v1, primed: p1, idx: i1 },
            FExpr::FcnIdx1 { offset: o2, dom_idx: d2, var: v2, primed: p2, idx: i2 },
        ) => o1 == o2 && d1 == d2 && v1 == v2 && p1 == p2 && same_fexpr(i1, i2),
        _ => false,
    }
}

fn dom_var_mask(d: &FDom) -> u64 {
    match d {
        FDom::ConstList(_) | FDom::IntRange { .. } => 0,
        FDom::ConstListExcept(_, e) | FDom::BitSetExpr { expr: e, .. } => expr_var_mask(e),
        FDom::Filtered { base, pred, .. } => dom_var_mask(base) | expr_var_mask(pred),
    }
}

fn expr_var_mask(e: &FExpr) -> u64 {
    match e {
        FExpr::Const(_) | FExpr::Local(_) => 0,
        FExpr::VarSlot { var, .. } => 1u64 << *var,
        FExpr::FcnIdx1 { var, idx, .. } => (1u64 << *var) | expr_var_mask(idx),
        FExpr::FcnIdx2 { var, idx1, idx2, .. } => (1u64 << *var) | expr_var_mask(idx1) | expr_var_mask(idx2),
        FExpr::Arith(_, a, b)
        | FExpr::Implies(a, b)
        | FExpr::Equiv(a, b)
        | FExpr::Eq(a, b)
        | FExpr::Neq(a, b)
        | FExpr::BitSetCup(a, b, _)
        | FExpr::BitSetCap(a, b, _)
        | FExpr::BitSetDiff(a, b, _) => expr_var_mask(a) | expr_var_mask(b),
        FExpr::Not(a) | FExpr::InRange(a, _) | FExpr::BitSetSingleton(a, _) | FExpr::BitSetCard(a) => expr_var_mask(a),
        FExpr::And(es) | FExpr::Or(es) => es.iter().fold(0u64, |m, x| m | expr_var_mask(x)),
        FExpr::If(c, t, f) => expr_var_mask(c) | expr_var_mask(t) | expr_var_mask(f),
        FExpr::In(a, d) => expr_var_mask(a) | dom_var_mask(d),
        FExpr::Forall { dom, body, .. } | FExpr::Exists { dom, body, .. } | FExpr::FilterCard { dom, pred: body, .. } => {
            dom_var_mask(dom) | expr_var_mask(body)
        }
        FExpr::FoldSum { offset: _, over, .. } => {
            // Find variable owning `offset`? We pass `var` mask conservatively by reading all bits, wait: FoldSum needs the variable bit!
            // Store `u64::MAX` or look up in `compile_fold_sum` — let's handle `FoldSum` accurately by finding the variable via `offset`?
            // Actually `u64::MAX` guarantees it is always checked cleanly, or better yet, let's check `offset` below!
            let _ = over;
            u64::MAX
        }
        FExpr::AllInRange { .. } | FExpr::RcdFieldsCheck { .. } => u64::MAX,
        FExpr::LetLocal { val, body, .. } => expr_var_mask(val) | expr_var_mask(body),
    }
}

fn fix_expr_var_mask(e: &FExpr, schema: &FlatSchema) -> u64 {
    match e {
        FExpr::FoldSum { offset, over, .. } => {
            let v = schema.vars.iter().position(|l| l.offset == *offset).map(|i| 1u64 << i).unwrap_or(u64::MAX);
            v | dom_var_mask_fixed(over, schema)
        }
        FExpr::AllInRange { offset, .. } | FExpr::RcdFieldsCheck { offset, .. } => {
            schema.vars.iter().position(|l| l.offset == *offset).map(|i| 1u64 << i).unwrap_or(u64::MAX)
        }
        FExpr::Arith(_, a, b)
        | FExpr::Implies(a, b)
        | FExpr::Equiv(a, b)
        | FExpr::Eq(a, b)
        | FExpr::Neq(a, b)
        | FExpr::BitSetCup(a, b, _)
        | FExpr::BitSetCap(a, b, _)
        | FExpr::BitSetDiff(a, b, _) => fix_expr_var_mask(a, schema) | fix_expr_var_mask(b, schema),
        FExpr::Not(a) | FExpr::InRange(a, _) | FExpr::BitSetSingleton(a, _) | FExpr::BitSetCard(a) => fix_expr_var_mask(a, schema),
        FExpr::And(es) | FExpr::Or(es) => es.iter().fold(0u64, |m, x| m | fix_expr_var_mask(x, schema)),
        FExpr::If(c, t, f) => fix_expr_var_mask(c, schema) | fix_expr_var_mask(t, schema) | fix_expr_var_mask(f, schema),
        FExpr::In(a, d) => fix_expr_var_mask(a, schema) | dom_var_mask_fixed(d, schema),
        FExpr::Forall { dom, body, .. } | FExpr::Exists { dom, body, .. } | FExpr::FilterCard { dom, pred: body, .. } => {
            dom_var_mask_fixed(dom, schema) | fix_expr_var_mask(body, schema)
        }
        FExpr::LetLocal { val, body, .. } => fix_expr_var_mask(val, schema) | fix_expr_var_mask(body, schema),
        _ => expr_var_mask(e),
    }
}

fn dom_var_mask_fixed(d: &FDom, schema: &FlatSchema) -> u64 {
    match d {
        FDom::ConstList(_) | FDom::IntRange { .. } => 0,
        FDom::ConstListExcept(_, e) | FDom::BitSetExpr { expr: e, .. } => fix_expr_var_mask(e, schema),
        FDom::Filtered { base, pred, .. } => dom_var_mask_fixed(base, schema) | fix_expr_var_mask(pred, schema),
    }
}

impl FlatProg {
    pub fn compile(setup: &Setup, schema: FlatSchema) -> Option<FlatProg> {
        if setup.next.len() != 1
            || setup.view.is_some()
            || setup.symmetry.is_some()
            || setup.alias.is_some()
            || !setup.action_constraints.is_empty()
            || !setup.implied_actions.is_empty()
            || !setup.properties.is_empty()
        {
            return None;
        }
        let nvars = schema.nvars;
        let all_vars_mask = if nvars == 64 { u64::MAX } else { (1u64 << nvars) - 1 };
        let empty_vals = setup.ev.empty();
        let mut comp = ProgCompiler {
            setup,
            schema,
            doms: Vec::new(),
            next_local: 0,
            empty_vals,
            const_cache: HashMap::new(),
            call_stack: Vec::new(),
        };
        let env = CompileEnv::empty();
        let next = comp.compile_action(&setup.next[0].ex, &env)?;

        let mut constraints = Vec::new();
        for c in &setup.constraints {
            comp.split_conjuncts(&c.ex, &env, &mut constraints)?;
        }
        for c in &mut constraints {
            c.var_mask = fix_expr_var_mask(&c.expr, &comp.schema);
        }

        let mut invariants = Vec::new();
        for inv in &setup.invariants {
            comp.split_conjuncts(&inv.ex, &env, &mut invariants)?;
        }
        for inv in &mut invariants {
            inv.var_mask = fix_expr_var_mask(&inv.expr, &comp.schema);
        }

        Some(FlatProg {
            schema: comp.schema,
            doms: comp.doms,
            next,
            constraints,
            invariants,
            all_vars_mask,
            nlocals: comp.next_local as usize,
        })
    }

    // ------------------------------------------------------------------------------------------ Evaluator

    #[inline]
    pub fn eval_expr(
        &self,
        e: &FExpr,
        cur: &[FlatWord],
        next: &[FlatWord],
        assigned_mask: u64,
        locals: &mut [FlatWord; MAX_LOCALS],
    ) -> FR<FlatWord> {
        match e {
            FExpr::Const(w) => Ok(*w),
            FExpr::Local(l) => Ok(locals[*l as usize]),
            FExpr::VarSlot { slot, var, primed } => {
                if *primed {
                    if (assigned_mask & (1u64 << *var)) == 0 {
                        return Err(FlatErr::Fallback);
                    }
                    Ok(next[*slot as usize])
                } else {
                    Ok(cur[*slot as usize])
                }
            }
            FExpr::FcnIdx1 { offset, dom_idx, var, primed, idx } => {
                let k = self.eval_expr(idx, cur, next, assigned_mask, locals)?;
                let pos = self.doms[*dom_idx as usize].lookup(k).ok_or(FlatErr::Fallback)?;
                if *primed {
                    if (assigned_mask & (1u64 << *var)) == 0 {
                        return Err(FlatErr::Fallback);
                    }
                    Ok(next[*offset as usize + pos])
                } else {
                    Ok(cur[*offset as usize + pos])
                }
            }
            FExpr::FcnIdx2 { offset, dom1_idx, dom2_idx, stride, var, primed, idx1, idx2 } => {
                let k1 = self.eval_expr(idx1, cur, next, assigned_mask, locals)?;
                let p1 = self.doms[*dom1_idx as usize].lookup(k1).ok_or(FlatErr::Fallback)?;
                let k2 = self.eval_expr(idx2, cur, next, assigned_mask, locals)?;
                let p2 = self.doms[*dom2_idx as usize].lookup(k2).ok_or(FlatErr::Fallback)?;
                let addr = *offset as usize + p1 * (*stride as usize) + p2;
                if *primed {
                    if (assigned_mask & (1u64 << *var)) == 0 {
                        return Err(FlatErr::Fallback);
                    }
                    Ok(next[addr])
                } else {
                    Ok(cur[addr])
                }
            }
            FExpr::Arith(op, a, b) => {
                let x = self.eval_expr(a, cur, next, assigned_mask, locals)?;
                let y = self.eval_expr(b, cur, next, assigned_mask, locals)?;
                if x.tag() != TAG_INT || y.tag() != TAG_INT {
                    return Err(FlatErr::Fallback);
                }
                let (p, q) = (x.as_int(), y.as_int());
                match op {
                    ArithOp::Plus => Ok(FlatWord::pack_int(p.checked_add(q).ok_or(FlatErr::Fallback)?)),
                    ArithOp::Minus => Ok(FlatWord::pack_int(p.checked_sub(q).ok_or(FlatErr::Fallback)?)),
                    ArithOp::Times => Ok(FlatWord::pack_int(p.checked_mul(q).ok_or(FlatErr::Fallback)?)),
                    ArithOp::Lt => Ok(FlatWord::pack_bool(p < q)),
                    ArithOp::Gt => Ok(FlatWord::pack_bool(p > q)),
                    ArithOp::Le => Ok(FlatWord::pack_bool(p <= q)),
                    ArithOp::Ge => Ok(FlatWord::pack_bool(p >= q)),
                    ArithOp::Mod => {
                        if q <= 0 {
                            return Err(FlatErr::Fallback);
                        }
                        let r = p % q;
                        Ok(FlatWord::pack_int(if r < 0 { r + q } else { r }))
                    }
                    ArithOp::Div => {
                        if q == 0 {
                            return Err(FlatErr::Fallback);
                        }
                        let mut d = p.wrapping_div(q);
                        if d < 0 && d.wrapping_mul(q) != p {
                            d -= 1;
                        }
                        Ok(FlatWord::pack_int(d))
                    }
                    ArithOp::Pow => {
                        if q < 0 || (p == 0 && q == 0) {
                            return Err(FlatErr::Fallback);
                        }
                        Ok(FlatWord::pack_int(p.checked_pow(q as u32).ok_or(FlatErr::Fallback)?))
                    }
                    ArithOp::DotDot => Err(FlatErr::Fallback),
                }
            }
            FExpr::Not(a) => {
                let x = self.eval_expr(a, cur, next, assigned_mask, locals)?;
                if x.tag() != TAG_BOOL {
                    return Err(FlatErr::Fallback);
                }
                Ok(FlatWord::pack_bool(!x.as_bool()))
            }
            FExpr::And(es) => {
                for x in es.iter() {
                    let v = self.eval_expr(x, cur, next, assigned_mask, locals)?;
                    if v.tag() != TAG_BOOL {
                        return Err(FlatErr::Fallback);
                    }
                    if !v.as_bool() {
                        return Ok(FlatWord::pack_bool(false));
                    }
                }
                Ok(FlatWord::pack_bool(true))
            }
            FExpr::Or(es) => {
                for x in es.iter() {
                    let v = self.eval_expr(x, cur, next, assigned_mask, locals)?;
                    if v.tag() != TAG_BOOL {
                        return Err(FlatErr::Fallback);
                    }
                    if v.as_bool() {
                        return Ok(FlatWord::pack_bool(true));
                    }
                }
                Ok(FlatWord::pack_bool(false))
            }
            FExpr::Implies(a, b) => {
                let x = self.eval_expr(a, cur, next, assigned_mask, locals)?;
                if x.tag() != TAG_BOOL {
                    return Err(FlatErr::Fallback);
                }
                if !x.as_bool() {
                    return Ok(FlatWord::pack_bool(true));
                }
                let y = self.eval_expr(b, cur, next, assigned_mask, locals)?;
                if y.tag() != TAG_BOOL {
                    return Err(FlatErr::Fallback);
                }
                Ok(FlatWord::pack_bool(y.as_bool()))
            }
            FExpr::Equiv(a, b) => {
                let x = self.eval_expr(a, cur, next, assigned_mask, locals)?;
                let y = self.eval_expr(b, cur, next, assigned_mask, locals)?;
                if x.tag() != TAG_BOOL || y.tag() != TAG_BOOL {
                    return Err(FlatErr::Fallback);
                }
                Ok(FlatWord::pack_bool(x.as_bool() == y.as_bool()))
            }
            FExpr::Eq(a, b) | FExpr::Neq(a, b) => {
                let neg = matches!(e, FExpr::Neq(..));
                let x = self.eval_expr(a, cur, next, assigned_mask, locals)?;
                let y = self.eval_expr(b, cur, next, assigned_mask, locals)?;
                let eq = flat_eq(x, y)?;
                Ok(FlatWord::pack_bool(eq != neg))
            }
            FExpr::If(c, t, f) => {
                let cv = self.eval_expr(c, cur, next, assigned_mask, locals)?;
                if cv.tag() != TAG_BOOL {
                    return Err(FlatErr::Fallback);
                }
                if cv.as_bool() {
                    self.eval_expr(t, cur, next, assigned_mask, locals)
                } else {
                    self.eval_expr(f, cur, next, assigned_mask, locals)
                }
            }
            FExpr::In(l, dom) => {
                let x = self.eval_expr(l, cur, next, assigned_mask, locals)?;
                let b = self.in_dom(x, dom, cur, next, assigned_mask, locals)?;
                Ok(FlatWord::pack_bool(b))
            }
            FExpr::InRange(l, pred) => {
                let x = self.eval_expr(l, cur, next, assigned_mask, locals)?;
                Ok(FlatWord::pack_bool(pred.holds(x)?))
            }
            FExpr::BitSetSingleton(e, bid) => {
                let x = self.eval_expr(e, cur, next, assigned_mask, locals)?;
                let bit = self.schema.bases[*bid as usize].bit_of(x).ok_or(FlatErr::Fallback)?;
                Ok(FlatWord::pack_bset(*bid, 1u64 << bit))
            }
            FExpr::BitSetCup(a, b, bid) => {
                let x = self.eval_expr(a, cur, next, assigned_mask, locals)?;
                let y = self.eval_expr(b, cur, next, assigned_mask, locals)?;
                if x.tag() != TAG_BSET || y.tag() != TAG_BSET || x.bset_base() != *bid || y.bset_base() != *bid {
                    return Err(FlatErr::Fallback);
                }
                Ok(FlatWord::pack_bset(*bid, x.bset_bits() | y.bset_bits()))
            }
            FExpr::BitSetCap(a, b, bid) => {
                let x = self.eval_expr(a, cur, next, assigned_mask, locals)?;
                let y = self.eval_expr(b, cur, next, assigned_mask, locals)?;
                if x.tag() != TAG_BSET || y.tag() != TAG_BSET || x.bset_base() != *bid || y.bset_base() != *bid {
                    return Err(FlatErr::Fallback);
                }
                Ok(FlatWord::pack_bset(*bid, x.bset_bits() & y.bset_bits()))
            }
            FExpr::BitSetDiff(a, b, bid) => {
                let x = self.eval_expr(a, cur, next, assigned_mask, locals)?;
                let y = self.eval_expr(b, cur, next, assigned_mask, locals)?;
                if x.tag() != TAG_BSET || y.tag() != TAG_BSET || x.bset_base() != *bid || y.bset_base() != *bid {
                    return Err(FlatErr::Fallback);
                }
                Ok(FlatWord::pack_bset(*bid, x.bset_bits() & !y.bset_bits()))
            }
            FExpr::BitSetCard(a) => {
                let x = self.eval_expr(a, cur, next, assigned_mask, locals)?;
                if x.tag() != TAG_BSET {
                    return Err(FlatErr::Fallback);
                }
                Ok(FlatWord::pack_int(x.bset_bits().count_ones() as i32))
            }
            FExpr::Forall { local, dom, body } => {
                let mut res = true;
                self.for_each_dom(dom, cur, next, assigned_mask, locals, &mut |locals| {
                    let v = self.eval_expr(body, cur, next, assigned_mask, locals)?;
                    if v.tag() != TAG_BOOL {
                        return Err(FlatErr::Fallback);
                    }
                    if !v.as_bool() {
                        res = false;
                        return Ok(false);
                    }
                    Ok(true)
                }, *local)?;
                Ok(FlatWord::pack_bool(res))
            }
            FExpr::Exists { local, dom, body } => {
                let mut res = false;
                self.for_each_dom(dom, cur, next, assigned_mask, locals, &mut |locals| {
                    let v = self.eval_expr(body, cur, next, assigned_mask, locals)?;
                    if v.tag() != TAG_BOOL {
                        return Err(FlatErr::Fallback);
                    }
                    if v.as_bool() {
                        res = true;
                        return Ok(false);
                    }
                    Ok(true)
                }, *local)?;
                Ok(FlatWord::pack_bool(res))
            }
            FExpr::FilterCard { local, dom, pred } => {
                let mut cnt: i32 = 0;
                self.for_each_dom(dom, cur, next, assigned_mask, locals, &mut |locals| {
                    let v = self.eval_expr(pred, cur, next, assigned_mask, locals)?;
                    if v.tag() != TAG_BOOL {
                        return Err(FlatErr::Fallback);
                    }
                    if v.as_bool() {
                        cnt = cnt.checked_add(1).ok_or(FlatErr::Fallback)?;
                    }
                    Ok(true)
                }, *local)?;
                Ok(FlatWord::pack_int(cnt))
            }
            FExpr::FoldSum { offset, dom_idx, over } => {
                let mut sum: i32 = 0;
                let dom = &self.doms[*dom_idx as usize];
                self.for_each_dom_val(over, cur, next, assigned_mask, locals, &mut |w| {
                    let pos = dom.lookup(w).ok_or(FlatErr::Fallback)?;
                    let elem = cur[*offset as usize + pos];
                    if elem.tag() != TAG_INT {
                        return Err(FlatErr::Fallback);
                    }
                    sum = sum.checked_add(elem.as_int()).ok_or(FlatErr::Fallback)?;
                    Ok(true)
                })?;
                Ok(FlatWord::pack_int(sum))
            }
            FExpr::AllInRange { offset, len, pred } => {
                let slice = &cur[*offset as usize..*offset as usize + *len as usize];
                for &w in slice {
                    if !pred.holds(w)? {
                        return Ok(FlatWord::pack_bool(false));
                    }
                }
                Ok(FlatWord::pack_bool(true))
            }
            FExpr::RcdFieldsCheck { offset: _, fields } => {
                for (slot, pred) in fields.iter() {
                    if !pred.holds(cur[*slot as usize])? {
                        return Ok(FlatWord::pack_bool(false));
                    }
                }
                Ok(FlatWord::pack_bool(true))
            }
            FExpr::LetLocal { local, val, body } => {
                let v = self.eval_expr(val, cur, next, assigned_mask, locals)?;
                locals[*local as usize] = v;
                self.eval_expr(body, cur, next, assigned_mask, locals)
            }
        }
    }

    fn in_dom(&self, x: FlatWord, dom: &FDom, cur: &[FlatWord], next: &[FlatWord], assigned_mask: u64, locals: &mut [FlatWord; MAX_LOCALS]) -> FR<bool> {
        match dom {
            FDom::ConstList(words) => RangePred::ConstSet(words.clone()).holds(x),
            FDom::ConstListExcept(words, ex) => {
                let exc = self.eval_expr(ex, cur, next, assigned_mask, locals)?;
                if flat_eq(x, exc)? {
                    return Ok(false);
                }
                RangePred::ConstSet(words.clone()).holds(x)
            }
            FDom::IntRange { lo, hi } => RangePred::IntRange(*lo, *hi).holds(x),
            FDom::BitSetExpr { expr, base_id } => {
                let s = self.eval_expr(expr, cur, next, assigned_mask, locals)?;
                if s.tag() != TAG_BSET || s.bset_base() != *base_id {
                    return Err(FlatErr::Fallback);
                }
                if x.tag() == TAG_MODEL {
                    let Some(bit) = self.schema.bases[*base_id as usize].bit_of(x) else { return Ok(false) };
                    return Ok((s.bset_bits() & (1u64 << bit)) != 0);
                }
                if let Some(bit) = self.schema.bases[*base_id as usize].bit_of(x) {
                    return Ok((s.bset_bits() & (1u64 << bit)) != 0);
                }
                if self.schema.bases[*base_id as usize].words.first().map_or(false, |w| w.tag() != x.tag()) {
                    return Err(FlatErr::Fallback);
                }
                Ok(false)
            }
            FDom::Filtered { base, local, pred } => {
                if !self.in_dom(x, base, cur, next, assigned_mask, locals)? {
                    return Ok(false);
                }
                locals[*local as usize] = x;
                let v = self.eval_expr(pred, cur, next, assigned_mask, locals)?;
                if v.tag() != TAG_BOOL {
                    return Err(FlatErr::Fallback);
                }
                Ok(v.as_bool())
            }
        }
    }

    fn for_each_dom(
        &self,
        dom: &FDom,
        cur: &[FlatWord],
        next: &[FlatWord],
        assigned_mask: u64,
        locals: &mut [FlatWord; MAX_LOCALS],
        f: &mut dyn FnMut(&mut [FlatWord; MAX_LOCALS]) -> FR<bool>,
        local: u16,
    ) -> FR<()> {
        match dom {
            FDom::ConstList(words) => {
                for &w in words.iter() {
                    locals[local as usize] = w;
                    if !f(locals)? {
                        break;
                    }
                }
                Ok(())
            }
            FDom::ConstListExcept(words, ex) => {
                let exc = self.eval_expr(ex, cur, next, assigned_mask, locals)?;
                for &w in words.iter() {
                    if flat_eq(w, exc)? {
                        continue;
                    }
                    locals[local as usize] = w;
                    if !f(locals)? {
                        break;
                    }
                }
                Ok(())
            }
            FDom::IntRange { lo, hi } => {
                let mut i = *lo;
                while i <= *hi {
                    locals[local as usize] = FlatWord::pack_int(i);
                    if !f(locals)? {
                        break;
                    }
                    if i == i32::MAX {
                        break;
                    }
                    i += 1;
                }
                Ok(())
            }
            FDom::BitSetExpr { expr, base_id } => {
                let s = self.eval_expr(expr, cur, next, assigned_mask, locals)?;
                if s.tag() != TAG_BSET || s.bset_base() != *base_id {
                    return Err(FlatErr::Fallback);
                }
                let base = &self.schema.bases[*base_id as usize];
                let mut mask = s.bset_bits();
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    locals[local as usize] = base.words[bit];
                    if !f(locals)? {
                        break;
                    }
                    mask &= mask - 1;
                }
                Ok(())
            }
            FDom::Filtered { base, local: pred_l, pred } => {
                self.for_each_dom_val(base, cur, next, assigned_mask, locals, &mut |w| {
                    // Wait: we need locals inside f; use nested loop via `for_each_dom_val_with_locals`
                    let _ = w;
                    Ok(true)
                })?;
                // Implement Filtered properly using recursive call with locals:
                self.for_each_dom_filtered(base, *pred_l, pred, cur, next, assigned_mask, locals, local, f)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn for_each_dom_filtered(
        &self,
        base: &FDom,
        pred_local: u16,
        pred: &FExpr,
        cur: &[FlatWord],
        next: &[FlatWord],
        assigned_mask: u64,
        locals: &mut [FlatWord; MAX_LOCALS],
        target_local: u16,
        f: &mut dyn FnMut(&mut [FlatWord; MAX_LOCALS]) -> FR<bool>,
    ) -> FR<()> {
        self.for_each_dom(
            base,
            cur,
            next,
            assigned_mask,
            locals,
            &mut |locals| {
                let w = locals[pred_local as usize];
                let p = self.eval_expr(pred, cur, next, assigned_mask, locals)?;
                if p.tag() != TAG_BOOL {
                    return Err(FlatErr::Fallback);
                }
                if p.as_bool() {
                    locals[target_local as usize] = w;
                    f(locals)
                } else {
                    Ok(true)
                }
            },
            pred_local,
        )
    }

    fn for_each_dom_val(
        &self,
        dom: &FDom,
        cur: &[FlatWord],
        next: &[FlatWord],
        assigned_mask: u64,
        locals: &mut [FlatWord; MAX_LOCALS],
        f: &mut dyn FnMut(FlatWord) -> FR<bool>,
    ) -> FR<()> {
        match dom {
            FDom::ConstList(words) => {
                for &w in words.iter() {
                    if !f(w)? {
                        break;
                    }
                }
                Ok(())
            }
            FDom::ConstListExcept(words, ex) => {
                let exc = self.eval_expr(ex, cur, next, assigned_mask, locals)?;
                for &w in words.iter() {
                    if flat_eq(w, exc)? {
                        continue;
                    }
                    if !f(w)? {
                        break;
                    }
                }
                Ok(())
            }
            FDom::IntRange { lo, hi } => {
                let mut i = *lo;
                while i <= *hi {
                    if !f(FlatWord::pack_int(i))? {
                        break;
                    }
                    if i == i32::MAX {
                        break;
                    }
                    i += 1;
                }
                Ok(())
            }
            FDom::BitSetExpr { expr, base_id } => {
                let s = self.eval_expr(expr, cur, next, assigned_mask, locals)?;
                if s.tag() != TAG_BSET || s.bset_base() != *base_id {
                    return Err(FlatErr::Fallback);
                }
                let base = &self.schema.bases[*base_id as usize];
                let mut mask = s.bset_bits();
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    if !f(base.words[bit])? {
                        break;
                    }
                    mask &= mask - 1;
                }
                Ok(())
            }
            FDom::Filtered { base, local, pred } => {
                let mut cont = true;
                self.for_each_dom(
                    base,
                    cur,
                    next,
                    assigned_mask,
                    locals,
                    &mut |locals| {
                        let w = locals[*local as usize];
                        let p = self.eval_expr(pred, cur, next, assigned_mask, locals)?;
                        if p.tag() != TAG_BOOL {
                            return Err(FlatErr::Fallback);
                        }
                        if p.as_bool() {
                            cont = f(w)?;
                            Ok(cont)
                        } else {
                            Ok(true)
                        }
                    },
                    *local,
                )?;
                Ok(())
            }
        }
    }

    // ------------------------------------------------------------------------------------------ Action Enumerator

    pub fn enum_next(
        &self,
        cur: &[FlatWord],
        succ_words: &mut Vec<FlatWord>,
        succ_dirty: &mut Vec<u64>,
    ) -> FR<usize> {
        let w = self.schema.total_words;
        let mut next = [FlatWord::UNDEF; MAX_FLAT_WORDS];
        next[..w].copy_from_slice(cur);
        let mut locals = [FlatWord::UNDEF; MAX_LOCALS];
        let mut nsucc = 0usize;
        self.enum_seq_tail(&self.next, &[], cur, &mut next[..w], 0, 0, &mut locals, &mut |next_s, assigned, dirty, _| {
            if assigned != self.all_vars_mask {
                return Err(FlatErr::Fallback);
            }
            succ_words.extend_from_slice(next_s);
            succ_dirty.push(dirty);
            nsucc += 1;
            Ok(())
        })?;
        Ok(nsucc)
    }

    #[allow(clippy::too_many_arguments)]
    fn enum_seq_tail(
        &self,
        act: &FAct,
        tail: &[FAct],
        cur: &[FlatWord],
        next: &mut [FlatWord],
        assigned: u64,
        dirty: u64,
        locals: &mut [FlatWord; MAX_LOCALS],
        leaf: &mut dyn FnMut(&mut [FlatWord], u64, u64, &mut [FlatWord; MAX_LOCALS]) -> FR<()>,
    ) -> FR<()> {
        match act {
            FAct::Guard(e) => {
                let v = self.eval_expr(e, cur, next, assigned, locals)?;
                if v.tag() != TAG_BOOL {
                    return Err(FlatErr::Fallback);
                }
                if !v.as_bool() {
                    return Ok(());
                }
                self.run_tail(tail, cur, next, assigned, dirty, locals, leaf)
            }
            FAct::Seq(items) => {
                if items.is_empty() {
                    self.run_tail(tail, cur, next, assigned, dirty, locals, leaf)
                } else {
                    self.enum_seq_list(items, 0, tail, cur, next, assigned, dirty, locals, leaf)
                }
            }
            FAct::Choice(items) => {
                for it in items.iter() {
                    self.enum_seq_tail(it, tail, cur, next, assigned, dirty, locals, leaf)?;
                }
                Ok(())
            }
            FAct::Switch { discr, arms } => {
                let d = self.eval_expr(discr, cur, next, assigned, locals)?;
                for (k, arm) in arms.iter() {
                    if flat_eq(d, *k)? {
                        return self.enum_seq_tail(arm, tail, cur, next, assigned, dirty, locals, leaf);
                    }
                }
                Ok(())
            }
            FAct::Exists { local, dom, body } => {
                self.for_each_dom_act(dom, cur, next, assigned, locals, *local, &mut |next, locals| {
                    self.enum_seq_tail(body, tail, cur, next, assigned, dirty, locals, leaf)
                })
            }
            FAct::If(c, t, f) => {
                let cv = self.eval_expr(c, cur, next, assigned, locals)?;
                if cv.tag() != TAG_BOOL {
                    return Err(FlatErr::Fallback);
                }
                if cv.as_bool() {
                    self.enum_seq_tail(t, tail, cur, next, assigned, dirty, locals, leaf)
                } else {
                    self.enum_seq_tail(f, tail, cur, next, assigned, dirty, locals, leaf)
                }
            }
            FAct::Unchanged(mask) => {
                let bit_overlap = assigned & *mask;
                if bit_overlap == 0 {
                    return self.run_tail(tail, cur, next, assigned | *mask, dirty, locals, leaf);
                }
                let mut m = bit_overlap;
                while m != 0 {
                    let v = m.trailing_zeros() as usize;
                    let lay = &self.schema.vars[v];
                    let off = lay.offset as usize;
                    let w = lay.width as usize;
                    if next[off..off + w] != cur[off..off + w] {
                        return Ok(());
                    }
                    m &= m - 1;
                }
                self.run_tail(tail, cur, next, assigned | *mask, dirty, locals, leaf)
            }
            FAct::AssignScalar { var, offset, val, expect_bset } => {
                let nv = self.eval_expr(val, cur, next, assigned, locals)?;
                match expect_bset {
                    Some(bid) => {
                        if nv.tag() != TAG_BSET || nv.bset_base() != *bid {
                            return Err(FlatErr::Fallback);
                        }
                    }
                    None => {
                        if nv.tag() == TAG_BSET || nv.tag() == TAG_UNDEF {
                            return Err(FlatErr::Fallback);
                        }
                    }
                }
                let bit = 1u64 << *var;
                let off = *offset as usize;
                if (assigned & bit) != 0 {
                    if flat_eq(next[off], nv)? {
                        return self.run_tail(tail, cur, next, assigned, dirty, locals, leaf);
                    }
                    return Ok(());
                }
                let old = next[off];
                next[off] = nv;
                let new_dirty = if nv != old { dirty | bit } else { dirty };
                let r = self.run_tail(tail, cur, next, assigned | bit, new_dirty, locals, leaf);
                next[off] = old;
                r
            }
            FAct::AssignRecord { var, offset, fields, expect_bsets } => {
                let bit = 1u64 << *var;
                if (assigned & bit) != 0 {
                    return Err(FlatErr::Fallback);
                }
                let off = *offset as usize;
                let mut new_vals = [FlatWord::UNDEF; 32];
                if fields.len() > 32 {
                    return Err(FlatErr::Fallback);
                }
                for (i, fx) in fields.iter().enumerate() {
                    let nv = self.eval_expr(fx, cur, next, assigned, locals)?;
                    match expect_bsets[i] {
                        Some(bid) => {
                            if nv.tag() != TAG_BSET || nv.bset_base() != bid {
                                return Err(FlatErr::Fallback);
                            }
                        }
                        None => {
                            if nv.tag() == TAG_BSET || nv.tag() == TAG_UNDEF {
                                return Err(FlatErr::Fallback);
                            }
                        }
                    }
                    new_vals[i] = nv;
                }
                let mut old_vals = [FlatWord::UNDEF; 32];
                old_vals[..fields.len()].copy_from_slice(&next[off..off + fields.len()]);
                let changed = new_vals[..fields.len()] != old_vals[..fields.len()];
                next[off..off + fields.len()].copy_from_slice(&new_vals[..fields.len()]);
                let new_dirty = if changed { dirty | bit } else { dirty };
                let r = self.run_tail(tail, cur, next, assigned | bit, new_dirty, locals, leaf);
                next[off..off + fields.len()].copy_from_slice(&old_vals[..fields.len()]);
                r
            }
            FAct::AssignExcept1 { var, offset, dom_idx, idx, val, at_local, expect_bset } => {
                let bit = 1u64 << *var;
                if (assigned & bit) != 0 {
                    return Err(FlatErr::Fallback);
                }
                let k = self.eval_expr(idx, cur, next, assigned, locals)?;
                let pos = self.doms[*dom_idx as usize].lookup(k);
                let Some(pos) = pos else {
                    // Out-of-domain EXCEPT leaves value unchanged in TLC (and prints a warning once on AST): fall back
                    return Err(FlatErr::Fallback);
                };
                let addr = *offset as usize + pos;
                let old = next[addr];
                if let Some(al) = at_local {
                    locals[*al as usize] = old;
                }
                let nv = self.eval_expr(val, cur, next, assigned, locals)?;
                match expect_bset {
                    Some(bid) => {
                        if nv.tag() != TAG_BSET || nv.bset_base() != *bid {
                            return Err(FlatErr::Fallback);
                        }
                    }
                    None => {
                        if nv.tag() == TAG_BSET || nv.tag() == TAG_UNDEF {
                            return Err(FlatErr::Fallback);
                        }
                    }
                }
                next[addr] = nv;
                let new_dirty = if nv != old { dirty | bit } else { dirty };
                let r = self.run_tail(tail, cur, next, assigned | bit, new_dirty, locals, leaf);
                next[addr] = old;
                r
            }
            FAct::AssignExcept2 { var, offset, dom1_idx, dom2_idx, stride, idx1, idx2, val, at_local, expect_bset } => {
                let bit = 1u64 << *var;
                if (assigned & bit) != 0 {
                    return Err(FlatErr::Fallback);
                }
                let k1 = self.eval_expr(idx1, cur, next, assigned, locals)?;
                let Some(p1) = self.doms[*dom1_idx as usize].lookup(k1) else { return Err(FlatErr::Fallback) };
                let k2 = self.eval_expr(idx2, cur, next, assigned, locals)?;
                let Some(p2) = self.doms[*dom2_idx as usize].lookup(k2) else { return Err(FlatErr::Fallback) };
                let addr = *offset as usize + p1 * (*stride as usize) + p2;
                let old = next[addr];
                if let Some(al) = at_local {
                    locals[*al as usize] = old;
                }
                let nv = self.eval_expr(val, cur, next, assigned, locals)?;
                match expect_bset {
                    Some(bid) => {
                        if nv.tag() != TAG_BSET || nv.bset_base() != *bid {
                            return Err(FlatErr::Fallback);
                        }
                    }
                    None => {
                        if nv.tag() == TAG_BSET || nv.tag() == TAG_UNDEF {
                            return Err(FlatErr::Fallback);
                        }
                    }
                }
                next[addr] = nv;
                let new_dirty = if nv != old { dirty | bit } else { dirty };
                let r = self.run_tail(tail, cur, next, assigned | bit, new_dirty, locals, leaf);
                next[addr] = old;
                r
            }
            FAct::LetLocal { local, val, body } => {
                let v = self.eval_expr(val, cur, next, assigned, locals)?;
                locals[*local as usize] = v;
                self.enum_seq_tail(body, tail, cur, next, assigned, dirty, locals, leaf)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn enum_seq_list(
        &self,
        items: &[FAct],
        idx: usize,
        tail: &[FAct],
        cur: &[FlatWord],
        next: &mut [FlatWord],
        assigned: u64,
        dirty: u64,
        locals: &mut [FlatWord; MAX_LOCALS],
        leaf: &mut dyn FnMut(&mut [FlatWord], u64, u64, &mut [FlatWord; MAX_LOCALS]) -> FR<()>,
    ) -> FR<()> {
        if idx + 1 == items.len() {
            return self.enum_seq_tail(&items[idx], tail, cur, next, assigned, dirty, locals, leaf);
        }
        if tail.is_empty() {
            return self.enum_seq_tail(&items[idx], &items[idx + 1..], cur, next, assigned, dirty, locals, leaf);
        }
        let rest = &items[idx + 1..];
        let act = &items[idx];
        self.enum_seq_tail(act, &[], cur, next, assigned, dirty, locals, &mut |next_s, a2, d2, locs| {
            self.enum_seq_list(rest, 0, tail, cur, next_s, a2, d2, locs, leaf)
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn run_tail(
        &self,
        tail: &[FAct],
        cur: &[FlatWord],
        next: &mut [FlatWord],
        assigned: u64,
        dirty: u64,
        locals: &mut [FlatWord; MAX_LOCALS],
        leaf: &mut dyn FnMut(&mut [FlatWord], u64, u64, &mut [FlatWord; MAX_LOCALS]) -> FR<()>,
    ) -> FR<()> {
        if tail.is_empty() {
            leaf(next, assigned, dirty, locals)
        } else {
            self.enum_seq_tail(&tail[0], &tail[1..], cur, next, assigned, dirty, locals, leaf)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn for_each_dom_act(
        &self,
        dom: &FDom,
        cur: &[FlatWord],
        next: &mut [FlatWord],
        assigned: u64,
        locals: &mut [FlatWord; MAX_LOCALS],
        local: u16,
        f: &mut dyn FnMut(&mut [FlatWord], &mut [FlatWord; MAX_LOCALS]) -> FR<()>,
    ) -> FR<()> {
        match dom {
            FDom::ConstList(words) => {
                for &w in words.iter() {
                    locals[local as usize] = w;
                    f(next, locals)?;
                }
                Ok(())
            }
            FDom::ConstListExcept(words, ex) => {
                let exc = self.eval_expr(ex, cur, next, assigned, locals)?;
                for &w in words.iter() {
                    if flat_eq(w, exc)? {
                        continue;
                    }
                    locals[local as usize] = w;
                    f(next, locals)?;
                }
                Ok(())
            }
            FDom::IntRange { lo, hi } => {
                let mut i = *lo;
                while i <= *hi {
                    locals[local as usize] = FlatWord::pack_int(i);
                    f(next, locals)?;
                    if i == i32::MAX {
                        break;
                    }
                    i += 1;
                }
                Ok(())
            }
            FDom::BitSetExpr { expr, base_id } => {
                let s = self.eval_expr(expr, cur, next, assigned, locals)?;
                if s.tag() != TAG_BSET || s.bset_base() != *base_id {
                    return Err(FlatErr::Fallback);
                }
                let base = &self.schema.bases[*base_id as usize];
                let mut mask = s.bset_bits();
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    locals[local as usize] = base.words[bit];
                    f(next, locals)?;
                    mask &= mask - 1;
                }
                Ok(())
            }
            FDom::Filtered { base, local: pred_l, pred } => self.for_each_dom_act(base, cur, next, assigned, locals, *pred_l, &mut |next, locals| {
                let w = locals[*pred_l as usize];
                let p = self.eval_expr(pred, cur, next, assigned, locals)?;
                if p.tag() != TAG_BOOL {
                    return Err(FlatErr::Fallback);
                }
                if p.as_bool() {
                    locals[local as usize] = w;
                    f(next, locals)
                } else {
                    Ok(())
                }
            }),
        }
    }

    #[inline]
    pub fn check_conjs(&self, conjs: &[FlatConj], state: &[FlatWord], dirty_mask: u64) -> FR<bool> {
        if conjs.is_empty() {
            return Ok(true);
        }
        let mut locals = [FlatWord::UNDEF; MAX_LOCALS];
        for c in conjs {
            if (c.var_mask & dirty_mask) == 0 {
                continue;
            }
            let v = self.eval_expr(&c.expr, state, &[], 0, &mut locals)?;
            if v.tag() != TAG_BOOL {
                return Err(FlatErr::Fallback);
            }
            if !v.as_bool() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[inline(always)]
pub fn flat_eq(a: FlatWord, b: FlatWord) -> FR<bool> {
    let ta = a.tag();
    let tb = b.tag();
    if ta == tb {
        if ta == TAG_BSET && a.bset_base() != b.bset_base() {
            if a.bset_bits() == 0 && b.bset_bits() == 0 {
                return Ok(true);
            }
            return Err(FlatErr::Fallback);
        }
        return Ok(a.0 == b.0);
    }
    if ta == TAG_MODEL || tb == TAG_MODEL {
        // Untyped model value compared with a non-model value is false (no error in TLC)
        return Ok(false);
    }
    Err(FlatErr::Fallback)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::register_model;
    use tla_sany::intern;

    fn val_fp(vals: &[Value]) -> u64 {
        let mut h = Hasher::new();
        for v in vals {
            v.hash_into(&mut h).unwrap();
        }
        h.finish()
    }

    #[test]
    fn flat_fp_matches_value_fp() {
        let m1 = intern::intern("ma");
        let m2 = intern::intern("mb");
        register_model(m1);
        register_model(m2);

        let b0 = BaseSet::from_sorted_values(vec![Value::Int(0), Value::Int(1)]).unwrap();
        let b1 = BaseSet::from_sorted_values(vec![Value::Model(m1), Value::Model(m2)]).unwrap();

        let tup_dom = DomSpec::Tuple1(3);
        let int_dom = DomSpec::IntRange { lo: 0, len: 3 };
        let rcd_dom = DomSpec::from_value_dom(&[Value::str("a"), Value::str("b")], false).unwrap();
        let mod_dom_vals = Value::set_from(vec![Value::Model(m1), Value::Model(m2)]).unwrap();
        let Value::Set(mod_dom_rc) = mod_dom_vals else { panic!() };
        let mod_dom = DomSpec::from_value_dom(&mod_dom_rc, false).unwrap();

        let schema = FlatSchema {
            vars: vec![
                VarLayout { offset: 0, width: 1, kind: VarKind::Scalar },
                VarLayout { offset: 1, width: 1, kind: VarKind::BitSet(0) },
                VarLayout { offset: 2, width: 3, kind: VarKind::Fcn1D { dom: tup_dom.clone(), elem: ElemKind::Scalar } },
                VarLayout {
                    offset: 5,
                    width: 3,
                    kind: VarKind::Fcn1D {
                        dom: int_dom.clone(),
                        elem: ElemKind::BitSet(1),
                    },
                },
                VarLayout {
                    offset: 8,
                    width: 2,
                    kind: VarKind::Fcn1D {
                        dom: rcd_dom.clone(),
                        elem: ElemKind::Scalar,
                    },
                },
                VarLayout {
                    offset: 10,
                    width: 4,
                    kind: VarKind::Fcn2D {
                        dom1: mod_dom.clone(),
                        dom2: DomSpec::Tuple1(2),
                        elem: ElemKind::Scalar,
                    },
                },
            ]
            .into_boxed_slice(),
            bases: vec![b0, b1],
            total_words: 14,
            nvars: 6,
        };

        let rcd = Value::record(vec![(intern::intern("a"), Value::Bool(true)), (intern::intern("b"), Value::Int(-7))]);
        let int_fcn = Value::fcn_sorted(
            vec![Value::Int(0), Value::Int(1), Value::Int(2)],
            vec![Value::empty_set(), Value::set_from(vec![Value::Model(m1)]).unwrap(), Value::set_from(vec![Value::Model(m1), Value::Model(m2)]).unwrap()],
        );
        let f2d = Value::fcn_sorted(
            mod_dom_rc.to_vec(),
            vec![Value::tuple(vec![Value::Int(10), Value::Int(20)]), Value::tuple(vec![Value::Int(30), Value::Int(40)])],
        );

        let st1 = vec![
            Value::str("hello"),
            Value::set_from(vec![Value::Int(0), Value::Int(1)]).unwrap(),
            Value::tuple(vec![Value::Int(3), Value::Int(4), Value::Int(5)]),
            int_fcn,
            rcd,
            f2d,
        ];

        let mut w1 = vec![FlatWord::UNDEF; schema.total_words];
        assert!(schema.encode_state(&st1, &mut w1));
        let mut vfps1 = vec![0u64; schema.nvars];
        schema.compute_var_fps(&w1, &mut vfps1);
        let mut vfps1_out = vec![0u64; schema.nvars];
        let fp1 = schema.state_fp_incremental(&w1, &vfps1, u64::MAX, &mut vfps1_out);
        assert_eq!(fp1, val_fp(&st1));

        // Update only var 2 (tuple) and var 5 (2D function) incrementally
        let mut st2 = st1.clone();
        st2[2] = Value::tuple(vec![Value::Int(3), Value::Int(99), Value::Int(5)]);
        st2[5] = Value::fcn_sorted(
            mod_dom_rc.to_vec(),
            vec![Value::tuple(vec![Value::Int(10), Value::Int(77)]), Value::tuple(vec![Value::Int(30), Value::Int(40)])],
        );
        let mut w2 = w1.clone();
        w2[3] = FlatWord::pack_int(99);
        w2[11] = FlatWord::pack_int(77);
        let dirty = (1u64 << 2) | (1u64 << 5);
        let mut vfps2 = vec![0u64; schema.nvars];
        let fp2 = schema.state_fp_incremental(&w2, &vfps1_out, dirty, &mut vfps2);
        assert_eq!(fp2, val_fp(&st2));
    }

    #[test]
    fn flat_roundtrip_materialize() {
        let b0 = BaseSet::from_sorted_values(vec![Value::Int(1), Value::Int(2)]).unwrap();
        let schema = FlatSchema {
            vars: vec![
                VarLayout { offset: 0, width: 1, kind: VarKind::Scalar },
                VarLayout { offset: 1, width: 1, kind: VarKind::BitSet(0) },
                VarLayout { offset: 2, width: 2, kind: VarKind::Fcn1D { dom: DomSpec::Tuple1(2), elem: ElemKind::Scalar } },
            ]
            .into_boxed_slice(),
            bases: vec![b0],
            total_words: 4,
            nvars: 3,
        };
        let st = vec![
            Value::Int(42),
            Value::set_from(vec![Value::Int(2)]).unwrap(),
            Value::tuple(vec![Value::Bool(false), Value::str("ok")]),
        ];
        let mut words = vec![FlatWord::UNDEF; 4];
        assert!(schema.encode_state(&st, &mut words));
        let back = schema.materialize(&words);
        for (a, b) in st.iter().zip(back.iter()) {
            assert!(a.eq_val(b).unwrap());
        }
    }

    #[test]
    fn flat_overflow_and_bounds_fallback() {
        let schema = FlatSchema {
            vars: vec![VarLayout { offset: 0, width: 2, kind: VarKind::Fcn1D { dom: DomSpec::Tuple1(2), elem: ElemKind::Scalar } }].into_boxed_slice(),
            bases: vec![],
            total_words: 2,
            nvars: 1,
        };
        fn assert_sync<T: Send + Sync>() {}
        assert_sync::<FlatProg>();
        let prog = FlatProg {
            schema,
            doms: vec![DomSpec::Tuple1(2)],
            next: FAct::Unchanged(1),
            constraints: vec![],
            invariants: vec![],
            all_vars_mask: 1,
            nlocals: 0,
        };
        let cur = [FlatWord::pack_int(i32::MAX), FlatWord::pack_int(1)];
        let mut locals = [FlatWord::UNDEF; MAX_LOCALS];
        let ovf = FExpr::Arith(
            ArithOp::Plus,
            Box::new(FExpr::VarSlot { slot: 0, var: 0, primed: false }),
            Box::new(FExpr::Const(FlatWord::pack_int(1))),
        );
        assert!(matches!(prog.eval_expr(&ovf, &cur, &[], 0, &mut locals), Err(FlatErr::Fallback)));
        let oob = FExpr::FcnIdx1 {
            offset: 0,
            dom_idx: 0,
            var: 0,
            primed: false,
            idx: Box::new(FExpr::Const(FlatWord::pack_int(3))),
        };
        assert!(matches!(prog.eval_expr(&oob, &cur, &[], 0, &mut locals), Err(FlatErr::Fallback)));
        let tag_err = FExpr::Eq(
            Box::new(FExpr::Const(FlatWord::pack_int(1))),
            Box::new(FExpr::Const(FlatWord::pack_bool(true))),
        );
        assert!(matches!(prog.eval_expr(&tag_err, &cur, &[], 0, &mut locals), Err(FlatErr::Fallback)));
    }
}
