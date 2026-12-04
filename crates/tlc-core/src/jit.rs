//! Track B of Issue #6: optional pure-Rust baseline x86-64 JIT tier (`--features jit`).
//!
//! Compiles `FlatProg` (`constraints`, `invariants`, and `next` `FAct`) into native
//! baseline x86-64 machine code stored in W^X executable memory (`VirtualAlloc`+`VirtualProtect`
//! on Windows; `mmap`+`mprotect` on Unix; non-x86_64 cleanly stubs `compile() -> None`).
//! Every arithmetic overflow, domain/bounds mismatch, tag mismatch, or unassigned primed
//! variable safely returns `-1` (or `TAG_UNDEF = 0`), triggering transparent fallback to `FlatProg`.

use crate::flat::{
    DomSpec, FAct, FDom, FExpr, FR, FlatConj, FlatErr, FlatProg, FlatWord, MAX_FLAT_WORDS,
    MAX_LOCALS, RangePred, TAG_BOOL, TAG_BSET, TAG_INT, TAG_MODEL, TAG_SHIFT, TAG_UNDEF, flat_eq,
};
use crate::ir::ArithOp;

#[cfg(not(target_arch = "x86_64"))]
pub struct JitProg;

#[cfg(not(target_arch = "x86_64"))]
impl JitProg {
    pub fn compile(_prog: &FlatProg) -> Option<Self> {
        None
    }

    pub fn enum_next(
        &self,
        prog: &FlatProg,
        cur: &[FlatWord],
        out_words: &mut Vec<FlatWord>,
        out_dirty: &mut Vec<u64>,
    ) -> FR<usize> {
        prog.enum_next(cur, out_words, out_dirty)
    }

    pub fn check_conjs(
        &self,
        prog: &FlatProg,
        conjs: &[FlatConj],
        _is_inv: bool,
        state: &[FlatWord],
        dirty_mask: u64,
    ) -> FR<bool> {
        prog.check_conjs(conjs, state, dirty_mask)
    }
}

#[cfg(target_arch = "x86_64")]
mod x64 {
    use super::*;

    const MAX_ASSIGN_RECORD_FIELDS: usize = 32;

    // ------------------------------------------------------------------------------------------ W^X ExecBuf

    pub(super) struct ExecBuf {
        ptr: *mut u8,
        size: usize,
    }

    unsafe impl Send for ExecBuf {}
    unsafe impl Sync for ExecBuf {}

    #[cfg(windows)]
    mod os_mem {
        use core::ffi::c_void;

        const MEM_COMMIT_RESERVE: u32 = 0x3000;
        const MEM_RELEASE: u32 = 0x8000;
        const PAGE_READWRITE: u32 = 0x04;
        const PAGE_EXECUTE_READ: u32 = 0x20;

        extern "system" {
            fn VirtualAlloc(addr: *mut u8, size: usize, alloc_type: u32, protect: u32) -> *mut u8;
            fn VirtualProtect(addr: *mut u8, size: usize, new_protect: u32, old_protect: *mut u32) -> i32;
            fn VirtualFree(addr: *mut u8, size: usize, free_type: u32) -> i32;
            fn GetCurrentProcess() -> *mut c_void;
            fn FlushInstructionCache(process: *mut c_void, base: *const u8, size: usize) -> i32;
        }

        pub unsafe fn alloc_rx(code: &[u8]) -> Option<(*mut u8, usize)> {
            let size = code.len().max(1);
            let ptr = VirtualAlloc(core::ptr::null_mut(), size, MEM_COMMIT_RESERVE, PAGE_READWRITE);
            if ptr.is_null() {
                return None;
            }
            core::ptr::copy_nonoverlapping(code.as_ptr(), ptr, code.len());
            let mut old = 0u32;
            if VirtualProtect(ptr, size, PAGE_EXECUTE_READ, &mut old) == 0 {
                VirtualFree(ptr, 0, MEM_RELEASE);
                return None;
            }
            FlushInstructionCache(GetCurrentProcess(), ptr, size);
            Some((ptr, size))
        }

        pub unsafe fn free_rx(ptr: *mut u8, _size: usize) {
            VirtualFree(ptr, 0, MEM_RELEASE);
        }
    }

    #[cfg(unix)]
    mod os_mem {
        const PROT_READ: i32 = 1;
        const PROT_WRITE: i32 = 2;
        const PROT_EXEC: i32 = 4;
        const MAP_PRIVATE: i32 = 2;
        #[cfg(target_os = "macos")]
        const MAP_ANON: i32 = 0x1000;
        #[cfg(not(target_os = "macos"))]
        const MAP_ANON: i32 = 0x20;

        extern "C" {
            fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, offset: isize) -> *mut u8;
            fn mprotect(addr: *mut u8, len: usize, prot: i32) -> i32;
            fn munmap(addr: *mut u8, len: usize) -> i32;
        }

        pub unsafe fn alloc_rx(code: &[u8]) -> Option<(*mut u8, usize)> {
            let size = code.len().max(1);
            let ptr = mmap(core::ptr::null_mut(), size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
            if ptr.is_null() || ptr == (-1isize) as *mut u8 {
                return None;
            }
            core::ptr::copy_nonoverlapping(code.as_ptr(), ptr, code.len());
            if mprotect(ptr, size, PROT_READ | PROT_EXEC) != 0 {
                munmap(ptr, size);
                return None;
            }
            Some((ptr, size))
        }

        pub unsafe fn free_rx(ptr: *mut u8, size: usize) {
            munmap(ptr, size);
        }
    }

    impl ExecBuf {
        fn new(code: &[u8]) -> Option<Self> {
            unsafe {
                let (ptr, size) = os_mem::alloc_rx(code)?;
                Some(ExecBuf { ptr, size })
            }
        }

        fn fn_at(&self, off: usize) -> unsafe extern "C" fn(*mut JitCtx) -> i64 {
            unsafe {
                let addr = self.ptr.add(off);
                core::mem::transmute::<*const u8, unsafe extern "C" fn(*mut JitCtx) -> i64>(addr)
            }
        }
    }

    impl Drop for ExecBuf {
        fn drop(&mut self) {
            unsafe { os_mem::free_rx(self.ptr, self.size) };
        }
    }

    // ------------------------------------------------------------------------------------------ Runtime Context & Assets

    #[derive(Default)]
    pub(super) struct JitAssets {
        fallback_exprs: Vec<FExpr>,
        word_lists: Vec<Box<[FlatWord]>>,
        range_preds: Vec<RangePred>,
        doms: Vec<FDom>,
    }

    #[repr(C)]
    pub(super) struct JitCtx {
        cur: *const u64,              // +0
        next: *mut u64,               // +8
        locals: *mut u64,             // +16
        assigned: u64,                // +24
        dirty: u64,                   // +32
        prog: *const FlatProg,        // +40
        assets: *const JitAssets,     // +48
        out_words: *mut Vec<FlatWord>,// +56
        out_dirty: *mut Vec<u64>,     // +64
        nsucc: usize,                 // +72
        width: usize,                 // +80
        all_vars_mask: u64,           // +88
    }

    const OFF_ASSIGNED: i32 = 24;
    const OFF_DIRTY: i32 = 32;

    unsafe extern "C" fn jit_eval_fexpr(ctx: *mut JitCtx, expr_idx: u32) -> u64 {
        let c = &mut *ctx;
        let prog = &*c.prog;
        let assets = &*c.assets;
        let cur = core::slice::from_raw_parts(c.cur as *const FlatWord, c.width);
        let next = if c.next.is_null() {
            &[]
        } else {
            core::slice::from_raw_parts(c.next as *const FlatWord, c.width)
        };
        let locals = &mut *(c.locals as *mut [FlatWord; MAX_LOCALS]);
        match prog.eval_expr(&assets.fallback_exprs[expr_idx as usize], cur, next, c.assigned, locals) {
            Ok(w) => w.0,
            Err(_) => 0,
        }
    }

    unsafe extern "C" fn jit_arith_slow(op: u32, p: i32, q: i32) -> u64 {
        match op {
            0 => {
                // Div (TLC floor div)
                if q == 0 {
                    return 0;
                }
                let mut d = p.wrapping_div(q);
                if d < 0 && d.wrapping_mul(q) != p {
                    d -= 1;
                }
                FlatWord::pack_int(d).0
            }
            1 => {
                // Mod
                if q <= 0 {
                    return 0;
                }
                let r = p % q;
                FlatWord::pack_int(if r < 0 { r + q } else { r }).0
            }
            2 => {
                // Pow
                if q < 0 || (p == 0 && q == 0) {
                    return 0;
                }
                match p.checked_pow(q as u32) {
                    Some(v) => FlatWord::pack_int(v).0,
                    None => 0,
                }
            }
            _ => 0,
        }
    }

    unsafe extern "C" fn jit_flat_eq(a: u64, b: u64) -> i64 {
        match flat_eq(FlatWord(a), FlatWord(b)) {
            Ok(true) => 1,
            Ok(false) => 0,
            Err(_) => -1,
        }
    }

    unsafe extern "C" fn jit_dom_lookup(ctx: *mut JitCtx, dom_idx: u32, key: u64) -> isize {
        let prog = &*(*ctx).prog;
        match prog.doms[dom_idx as usize].lookup(FlatWord(key)) {
            Some(pos) => pos as isize,
            None => -1,
        }
    }

    unsafe extern "C" fn jit_bset_singleton(ctx: *mut JitCtx, elem: u64, bid: u32) -> u64 {
        let prog = &*(*ctx).prog;
        match prog.schema.bases[bid as usize].bit_of(FlatWord(elem)) {
            Some(bit) => FlatWord::pack_bset(bid as u16, 1u64 << bit).0,
            None => 0,
        }
    }

    unsafe extern "C" fn jit_range_holds(ctx: *mut JitCtx, pred_idx: u32, word: u64) -> i64 {
        let assets = &*(*ctx).assets;
        match assets.range_preds[pred_idx as usize].holds(FlatWord(word)) {
            Ok(true) => 1,
            Ok(false) => 0,
            Err(_) => -1,
        }
    }

    unsafe extern "C" fn jit_in_dom(ctx: *mut JitCtx, dom_idx: u32, word: u64) -> i64 {
        let c = &mut *ctx;
        let prog = &*c.prog;
        let assets = &*c.assets;
        let cur = core::slice::from_raw_parts(c.cur as *const FlatWord, c.width);
        let next = if c.next.is_null() {
            &[]
        } else {
            core::slice::from_raw_parts(c.next as *const FlatWord, c.width)
        };
        let locals = &mut *(c.locals as *mut [FlatWord; MAX_LOCALS]);
        match eval_in_dom(prog, FlatWord(word), &assets.doms[dom_idx as usize], cur, next, c.assigned, locals) {
            Ok(true) => 1,
            Ok(false) => 0,
            Err(_) => -1,
        }
    }

    fn eval_in_dom(
        prog: &FlatProg,
        x: FlatWord,
        dom: &FDom,
        cur: &[FlatWord],
        next: &[FlatWord],
        assigned_mask: u64,
        locals: &mut [FlatWord; MAX_LOCALS],
    ) -> FR<bool> {
        match dom {
            FDom::ConstList(words) => RangePred::ConstSet(words.clone()).holds(x),
            FDom::ConstListExcept(words, ex) => {
                let exc = prog.eval_expr(ex, cur, next, assigned_mask, locals)?;
                if flat_eq(x, exc)? {
                    return Ok(false);
                }
                RangePred::ConstSet(words.clone()).holds(x)
            }
            FDom::IntRange { lo, hi } => RangePred::IntRange(*lo, *hi).holds(x),
            FDom::BitSetExpr { expr, base_id } => {
                let s = prog.eval_expr(expr, cur, next, assigned_mask, locals)?;
                if s.tag() != TAG_BSET || s.bset_base() != *base_id {
                    return Err(FlatErr::Fallback);
                }
                let base = &prog.schema.bases[*base_id as usize];
                if let Some(bit) = base.bit_of(x) {
                    return Ok((s.bset_bits() & (1u64 << bit)) != 0);
                }
                if x.tag() == TAG_MODEL {
                    return Ok(false);
                }
                if base.words.first().map_or(false, |w| w.tag() != x.tag()) {
                    return Err(FlatErr::Fallback);
                }
                Ok(false)
            }
            FDom::Filtered { base, local, pred } => {
                if !eval_in_dom(prog, x, base, cur, next, assigned_mask, locals)? {
                    return Ok(false);
                }
                locals[*local as usize] = x;
                let v = prog.eval_expr(pred, cur, next, assigned_mask, locals)?;
                if v.tag() != TAG_BOOL {
                    return Err(FlatErr::Fallback);
                }
                Ok(v.as_bool())
            }
        }
    }

    unsafe extern "C" fn jit_unchanged_check(ctx: *mut JitCtx, overlap_mask: u64) -> i64 {
        let c = &*ctx;
        let prog = &*c.prog;
        let cur = core::slice::from_raw_parts(c.cur, c.width);
        let next = core::slice::from_raw_parts(c.next, c.width);
        let mut m = overlap_mask;
        while m != 0 {
            let v = m.trailing_zeros() as usize;
            let lay = &prog.schema.vars[v];
            let off = lay.offset as usize;
            let w = lay.width as usize;
            if next[off..off + w] != cur[off..off + w] {
                return 0;
            }
            m &= m - 1;
        }
        1
    }

    unsafe extern "C" fn jit_bset_base_ptr(ctx: *mut JitCtx, bid: u32) -> *const u64 {
        let prog = &*(*ctx).prog;
        prog.schema.bases[bid as usize].words.as_ptr() as *const u64
    }

    unsafe extern "C" fn jit_emit_succ(ctx: *mut JitCtx) -> i64 {
        let c = &mut *ctx;
        if c.assigned != c.all_vars_mask {
            return -1;
        }
        let next = core::slice::from_raw_parts(c.next as *const FlatWord, c.width);
        (*c.out_words).extend_from_slice(next);
        (*c.out_dirty).push(c.dirty);
        c.nsucc += 1;
        0
    }

    // ------------------------------------------------------------------------------------------ Baseline x86-64 Assembler

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    #[repr(u8)]
    enum Reg {
        Rax = 0,
        Rcx = 1,
        Rdx = 2,
        Rbx = 3,
        Rsp = 4,
        Rbp = 5,
        Rsi = 6,
        Rdi = 7,
        R8 = 8,
        R9 = 9,
        R10 = 10,
        R11 = 11,
        R12 = 12,
        R13 = 13,
        R14 = 14,
        R15 = 15,
    }

    #[derive(Clone, Copy)]
    struct Label(usize);

    enum CArg {
        Ctx,
        Rax,
        Imm(u64),
        Spill(u32),
    }

    struct Asm {
        code: Vec<u8>,
        labels: Vec<Option<usize>>,
        fixups: Vec<(usize, usize)>,
        frame_patches: Vec<usize>,
        next_slot: u32,
        max_slots: u32,
    }

    impl Asm {
        fn new() -> Self {
            Asm {
                code: Vec::with_capacity(1024),
                labels: Vec::new(),
                fixups: Vec::new(),
                frame_patches: Vec::new(),
                next_slot: 0,
                max_slots: 0,
            }
        }

        fn alloc_slot(&mut self) -> u32 {
            let s = self.next_slot;
            self.next_slot += 1;
            if self.next_slot > self.max_slots {
                self.max_slots = self.next_slot;
            }
            s
        }

        fn save_slots(&self) -> u32 {
            self.next_slot
        }

        fn restore_slots(&mut self, mark: u32) {
            self.next_slot = mark;
        }

        #[inline]
        fn slot_disp(slot: u32) -> i32 {
            32 + (slot as i32) * 8
        }

        fn new_label(&mut self) -> Label {
            let id = self.labels.len();
            self.labels.push(None);
            Label(id)
        }

        fn bind(&mut self, l: Label) {
            self.labels[l.0] = Some(self.code.len());
        }

        #[inline]
        fn emit(&mut self, b: u8) {
            self.code.push(b);
        }

        #[inline]
        fn emit_u32(&mut self, v: u32) {
            self.code.extend_from_slice(&v.to_le_bytes());
        }

        #[inline]
        fn emit_i32(&mut self, v: i32) {
            self.code.extend_from_slice(&v.to_le_bytes());
        }

        #[inline]
        fn emit_u64(&mut self, v: u64) {
            self.code.extend_from_slice(&v.to_le_bytes());
        }

        #[inline]
        fn rex(&mut self, w: bool, r: Reg, x: Reg, b: Reg) {
            let r = r as u8;
            let x = x as u8;
            let b = b as u8;
            let byte = 0x40 | ((w as u8) << 3) | ((r >> 3) << 2) | ((x >> 3) << 1) | (b >> 3);
            if byte != 0x40 {
                self.emit(byte);
            }
        }

        #[inline]
        fn modrm(&mut self, m: u8, reg: Reg, rm: Reg) {
            self.emit((m << 6) | (((reg as u8) & 7) << 3) | ((rm as u8) & 7));
        }

        fn mem_disp(&mut self, reg: Reg, base: Reg, disp: i32) {
            if (-128..=127).contains(&disp) {
                self.modrm(1, reg, base);
                if ((base as u8) & 7) == 4 {
                    self.emit(0x24);
                }
                self.emit(disp as i8 as u8);
            } else {
                self.modrm(2, reg, base);
                if ((base as u8) & 7) == 4 {
                    self.emit(0x24);
                }
                self.emit_i32(disp);
            }
        }

        fn push(&mut self, r: Reg) {
            let id = r as u8;
            if id >= 8 {
                self.emit(0x41);
            }
            self.emit(0x50 + (id & 7));
        }

        fn pop(&mut self, r: Reg) {
            let id = r as u8;
            if id >= 8 {
                self.emit(0x41);
            }
            self.emit(0x58 + (id & 7));
        }

        fn ret(&mut self) {
            self.emit(0xC3);
        }

        fn mov64_imm(&mut self, dst: Reg, imm: u64) {
            self.rex(true, Reg::Rax, Reg::Rax, dst);
            self.emit(0xB8 + ((dst as u8) & 7));
            self.emit_u64(imm);
        }

        fn mov32_imm(&mut self, dst: Reg, imm: u32) {
            if (dst as u8) >= 8 {
                self.emit(0x41);
            }
            self.emit(0xB8 + ((dst as u8) & 7));
            self.emit_u32(imm);
        }

        fn mov_rr(&mut self, dst: Reg, src: Reg) {
            self.rex(true, src, Reg::Rax, dst);
            self.emit(0x89);
            self.modrm(3, src, dst);
        }

        fn mov32_rr(&mut self, dst: Reg, src: Reg) {
            self.rex(false, src, Reg::Rax, dst);
            self.emit(0x89);
            self.modrm(3, src, dst);
        }

        fn mov_rm(&mut self, dst: Reg, base: Reg, disp: i32) {
            self.rex(true, dst, Reg::Rax, base);
            self.emit(0x8B);
            self.mem_disp(dst, base, disp);
        }

        fn mov_mr(&mut self, base: Reg, disp: i32, src: Reg) {
            self.rex(true, src, Reg::Rax, base);
            self.emit(0x89);
            self.mem_disp(src, base, disp);
        }

        fn mov_rm_idx8(&mut self, dst: Reg, base: Reg, idx: Reg) {
            debug_assert!(idx != Reg::Rsp);
            self.rex(true, dst, idx, base);
            self.emit(0x8B);
            if ((base as u8) & 7) == 5 {
                self.modrm(1, dst, Reg::Rsp);
                self.emit((3 << 6) | (((idx as u8) & 7) << 3) | ((base as u8) & 7));
                self.emit(0);
            } else {
                self.modrm(0, dst, Reg::Rsp);
                self.emit((3 << 6) | (((idx as u8) & 7) << 3) | ((base as u8) & 7));
            }
        }

        fn mov_mr_idx8(&mut self, base: Reg, idx: Reg, src: Reg) {
            debug_assert!(idx != Reg::Rsp);
            self.rex(true, src, idx, base);
            self.emit(0x89);
            if ((base as u8) & 7) == 5 {
                self.modrm(1, src, Reg::Rsp);
                self.emit((3 << 6) | (((idx as u8) & 7) << 3) | ((base as u8) & 7));
                self.emit(0);
            } else {
                self.modrm(0, src, Reg::Rsp);
                self.emit((3 << 6) | (((idx as u8) & 7) << 3) | ((base as u8) & 7));
            }
        }

        fn movsxd(&mut self, dst: Reg, src: Reg) {
            self.rex(true, dst, Reg::Rax, src);
            self.emit(0x63);
            self.modrm(3, dst, src);
        }

        fn load_slot(&mut self, dst: Reg, slot: u32) {
            self.mov_rm(dst, Reg::Rbp, Self::slot_disp(slot));
        }

        fn store_slot(&mut self, slot: u32, src: Reg) {
            self.mov_mr(Reg::Rbp, Self::slot_disp(slot), src);
        }

        fn alu_rr(&mut self, op: u8, dst: Reg, src: Reg) {
            self.rex(true, src, Reg::Rax, dst);
            self.emit(op);
            self.modrm(3, src, dst);
        }

        fn alu32_rr(&mut self, op: u8, dst: Reg, src: Reg) {
            self.rex(false, src, Reg::Rax, dst);
            self.emit(op);
            self.modrm(3, src, dst);
        }

        fn imul32_rr(&mut self, dst: Reg, src: Reg) {
            self.rex(false, dst, Reg::Rax, src);
            self.emit(0x0F);
            self.emit(0xAF);
            self.modrm(3, dst, src);
        }

        fn imul_rr(&mut self, dst: Reg, src: Reg) {
            self.rex(true, dst, Reg::Rax, src);
            self.emit(0x0F);
            self.emit(0xAF);
            self.modrm(3, dst, src);
        }

        fn alu_ri32(&mut self, subop: u8, dst: Reg, imm: i32) {
            self.rex(true, Reg::Rax, Reg::Rax, dst);
            if (-128..=127).contains(&imm) {
                self.emit(0x83);
                self.emit(0xC0 | (subop << 3) | ((dst as u8) & 7));
                self.emit(imm as i8 as u8);
            } else {
                self.emit(0x81);
                self.emit(0xC0 | (subop << 3) | ((dst as u8) & 7));
                self.emit_i32(imm);
            }
        }

        fn alu32_ri32(&mut self, subop: u8, dst: Reg, imm: i32) {
            self.rex(false, Reg::Rax, Reg::Rax, dst);
            if (-128..=127).contains(&imm) {
                self.emit(0x83);
                self.emit(0xC0 | (subop << 3) | ((dst as u8) & 7));
                self.emit(imm as i8 as u8);
            } else {
                self.emit(0x81);
                self.emit(0xC0 | (subop << 3) | ((dst as u8) & 7));
                self.emit_i32(imm);
            }
        }

        fn alu_ri32_full(&mut self, subop: u8, dst: Reg, imm: i32) {
            self.rex(true, Reg::Rax, Reg::Rax, dst);
            self.emit(0x81);
            self.emit(0xC0 | (subop << 3) | ((dst as u8) & 7));
            let pos = self.code.len();
            self.emit_i32(imm);
            self.frame_patches.push(pos);
        }

        fn test_rr(&mut self, a: Reg, b: Reg) {
            self.rex(true, b, Reg::Rax, a);
            self.emit(0x85);
            self.modrm(3, b, a);
        }

        fn test_ri8(&mut self, a: Reg, imm: u8) {
            self.rex(false, Reg::Rax, Reg::Rax, a);
            self.emit(0xF6);
            self.emit(0xC0 | ((a as u8) & 7));
            self.emit(imm);
        }

        fn shr_imm(&mut self, dst: Reg, imm: u8) {
            self.rex(true, Reg::Rax, Reg::Rax, dst);
            self.emit(0xC1);
            self.emit(0xE8 | ((dst as u8) & 7));
            self.emit(imm);
        }

        fn bsf(&mut self, dst: Reg, src: Reg) {
            self.rex(true, dst, Reg::Rax, src);
            self.emit(0x0F);
            self.emit(0xBC);
            self.modrm(3, dst, src);
        }

        fn setcc_al(&mut self, cc: u8) {
            self.emit(0x0F);
            self.emit(cc);
            self.emit(0xC0);
        }

        fn movzx_r64_al(&mut self, dst: Reg) {
            self.rex(true, dst, Reg::Rax, Reg::Rax);
            self.emit(0x0F);
            self.emit(0xB6);
            self.modrm(3, dst, Reg::Rax);
        }

        fn jmp(&mut self, l: Label) {
            self.emit(0xE9);
            let pos = self.code.len();
            self.emit_i32(0);
            self.fixups.push((pos, l.0));
        }

        fn jcc(&mut self, cc: u8, l: Label) {
            self.emit(0x0F);
            self.emit(cc);
            let pos = self.code.len();
            self.emit_i32(0);
            self.fixups.push((pos, l.0));
        }

        fn call_lbl(&mut self, l: Label) {
            self.emit(0xE8);
            let pos = self.code.len();
            self.emit_i32(0);
            self.fixups.push((pos, l.0));
        }

        fn call_c(&mut self, addr: usize, args: &[CArg]) {
            #[cfg(windows)]
            const ABI_REGS: [Reg; 4] = [Reg::Rcx, Reg::Rdx, Reg::R8, Reg::R9];
            #[cfg(unix)]
            const ABI_REGS: [Reg; 4] = [Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::Rcx];

            debug_assert!(args.len() <= 4);
            // Place `Rax` first so no argument register ever overwrites `RAX`.
            for (i, a) in args.iter().enumerate() {
                if matches!(a, CArg::Rax) {
                    self.mov_rr(ABI_REGS[i], Reg::Rax);
                }
            }
            for (i, a) in args.iter().enumerate() {
                match a {
                    CArg::Rax => {}
                    CArg::Ctx => self.mov_rr(ABI_REGS[i], Reg::R15),
                    CArg::Imm(v) => self.mov64_imm(ABI_REGS[i], *v),
                    CArg::Spill(slot) => self.load_slot(ABI_REGS[i], *slot),
                }
            }
            self.mov64_imm(Reg::R10, addr as u64);
            self.emit(0x41);
            self.emit(0xFF);
            self.emit(0xD2); // call r10
        }

        fn check_tag(&mut self, reg: Reg, tag: u64, bail: Label) {
            self.mov_rr(Reg::R11, reg);
            self.shr_imm(Reg::R11, TAG_SHIFT as u8);
            self.alu32_ri32(7, Reg::R11, tag as i32);
            self.jcc(0x85, bail); // jne
        }

        fn check_bset(&mut self, reg: Reg, bid: u16, bail: Label) {
            self.mov_rr(Reg::R11, reg);
            self.shr_imm(Reg::R11, 48);
            let expected = ((TAG_BSET as i32) << 12) | (bid as i32);
            self.alu32_ri32(7, Reg::R11, expected);
            self.jcc(0x85, bail); // jne
        }

        fn pack_int_from_eax(&mut self) {
            // Zero-extend eax into rax, then OR TAG_INT tag
            self.mov32_rr(Reg::Rax, Reg::Rax);
            self.mov64_imm(Reg::R11, TAG_INT << TAG_SHIFT);
            self.alu_rr(0x09, Reg::Rax, Reg::R11);
        }

        fn pack_bool_from_al(&mut self) {
            self.movzx_r64_al(Reg::Rax);
            self.mov64_imm(Reg::R11, TAG_BOOL << TAG_SHIFT);
            self.alu_rr(0x09, Reg::Rax, Reg::R11);
        }

        fn emit_prologue(&mut self) {
            #[cfg(windows)]
            const FIRST_ARG: Reg = Reg::Rcx;
            #[cfg(unix)]
            const FIRST_ARG: Reg = Reg::Rdi;

            self.push(Reg::Rbp);
            self.push(Reg::Rbx);
            self.push(Reg::R12);
            self.push(Reg::R13);
            self.push(Reg::R14);
            self.push(Reg::R15);
            #[cfg(windows)]
            {
                self.push(Reg::Rdi);
                self.push(Reg::Rsi);
            }
            self.alu_ri32_full(5, Reg::Rsp, 40); // sub rsp, FRAME_BYTES (patched)
            self.mov_rr(Reg::Rbp, Reg::Rsp);
            self.mov_rr(Reg::R15, FIRST_ARG);
            self.mov_rm(Reg::R12, Reg::R15, 0);  // cur
            self.mov_rm(Reg::R13, Reg::R15, 8);  // next
            self.mov_rm(Reg::R14, Reg::R15, 16); // locals
        }

        fn emit_epilogue(&mut self) {
            self.mov_rr(Reg::Rsp, Reg::Rbp);
            self.alu_ri32_full(0, Reg::Rsp, 40); // add rsp, FRAME_BYTES (patched)
            #[cfg(windows)]
            {
                self.pop(Reg::Rsi);
                self.pop(Reg::Rdi);
            }
            self.pop(Reg::R15);
            self.pop(Reg::R14);
            self.pop(Reg::R13);
            self.pop(Reg::R12);
            self.pop(Reg::Rbx);
            self.pop(Reg::Rbp);
            self.ret();
        }

        fn finalize(mut self) -> Option<Vec<u8>> {
            let bytes_needed = (self.max_slots as i32) * 8 + 32;
            let frame_bytes = ((bytes_needed + 15) & !15) + 8; // always % 16 == 8
            for pos in self.frame_patches {
                let le = frame_bytes.to_le_bytes();
                self.code[pos..pos + 4].copy_from_slice(&le);
            }
            for (pos, lid) in self.fixups {
                let target = self.labels[lid]?;
                let rel = (target as isize) - ((pos + 4) as isize);
                let rel32 = i32::try_from(rel).ok()?;
                self.code[pos..pos + 4].copy_from_slice(&rel32.to_le_bytes());
            }
            Some(self.code)
        }
    }

    // ------------------------------------------------------------------------------------------ Compiler

    struct FuncCompiler<'a> {
        prog: &'a FlatProg,
        assets: &'a mut JitAssets,
        a: Asm,
        bail: Label,
        subs: Vec<SubTask>,
    }

    struct SubTask {
        label: Label,
        tail_idx: usize,
        items: Vec<FAct>,
        outer_tail: Option<Label>,
    }

    impl<'a> FuncCompiler<'a> {
        fn add_fallback_expr(&mut self, e: &FExpr) -> u32 {
            let id = self.assets.fallback_exprs.len() as u32;
            self.assets.fallback_exprs.push(e.clone());
            id
        }

        fn add_word_list(&mut self, words: &[FlatWord]) -> u32 {
            let id = self.assets.word_lists.len() as u32;
            self.assets.word_lists.push(words.to_vec().into_boxed_slice());
            id
        }

        fn add_range_pred(&mut self, p: &RangePred) -> u32 {
            let id = self.assets.range_preds.len() as u32;
            self.assets.range_preds.push(p.clone());
            id
        }

        fn add_dom(&mut self, d: &FDom) -> u32 {
            let id = self.assets.doms.len() as u32;
            self.assets.doms.push(d.clone());
            id
        }

        /// Emit `rax = flat_word(e)` or jump to `self.bail` on fallback.
        fn emit_expr(&mut self, e: &FExpr) {
            match e {
                FExpr::Const(w) => {
                    self.a.mov64_imm(Reg::Rax, w.0);
                }
                FExpr::Local(l) => {
                    self.a.mov_rm(Reg::Rax, Reg::R14, (*l as i32) * 8);
                }
                FExpr::VarSlot { slot, var, primed } => {
                    if *primed {
                        self.emit_check_assigned(*var);
                        self.a.mov_rm(Reg::Rax, Reg::R13, (*slot as i32) * 8);
                    } else {
                        self.a.mov_rm(Reg::Rax, Reg::R12, (*slot as i32) * 8);
                    }
                }
                FExpr::FcnIdx1 { offset, dom_idx, var, primed, idx } => {
                    self.emit_expr(idx);
                    self.emit_dom_pos(*dom_idx); // rax -> 0-based pos
                    self.a.alu_ri32(0, Reg::Rax, *offset as i32);
                    if *primed {
                        self.emit_check_assigned(*var);
                        self.a.mov_rm_idx8(Reg::Rax, Reg::R13, Reg::Rax);
                    } else {
                        self.a.mov_rm_idx8(Reg::Rax, Reg::R12, Reg::Rax);
                    }
                }
                FExpr::FcnIdx2 { offset, dom1_idx, dom2_idx, stride, var, primed, idx1, idx2 } => {
                    let s = self.a.save_slots();
                    let sl1 = self.a.alloc_slot();
                    self.emit_expr(idx1);
                    self.emit_dom_pos(*dom1_idx);
                    self.a.mov64_imm(Reg::R11, *stride as u64);
                    self.a.imul_rr(Reg::Rax, Reg::R11);
                    self.a.alu_ri32(0, Reg::Rax, *offset as i32);
                    self.a.store_slot(sl1, Reg::Rax);
                    self.emit_expr(idx2);
                    self.emit_dom_pos(*dom2_idx);
                    self.a.load_slot(Reg::R11, sl1);
                    self.a.alu_rr(0x01, Reg::Rax, Reg::R11);
                    self.a.restore_slots(s);
                    if *primed {
                        self.emit_check_assigned(*var);
                        self.a.mov_rm_idx8(Reg::Rax, Reg::R13, Reg::Rax);
                    } else {
                        self.a.mov_rm_idx8(Reg::Rax, Reg::R12, Reg::Rax);
                    }
                }
                FExpr::Arith(op, lhs, rhs) => {
                    let s = self.a.save_slots();
                    let sl = self.a.alloc_slot();
                    self.emit_expr(lhs);
                    self.a.check_tag(Reg::Rax, TAG_INT, self.bail);
                    self.a.store_slot(sl, Reg::Rax);
                    self.emit_expr(rhs);
                    self.a.check_tag(Reg::Rax, TAG_INT, self.bail);
                    self.a.mov_rr(Reg::Rcx, Reg::Rax); // rcx = rhs
                    self.a.load_slot(Reg::Rax, sl);    // rax = lhs
                    self.a.restore_slots(s);
                    match op {
                        ArithOp::Plus => {
                            self.a.alu32_rr(0x01, Reg::Rax, Reg::Rcx); // add eax, ecx
                            self.a.jcc(0x80, self.bail);               // jo bail
                            self.a.pack_int_from_eax();
                        }
                        ArithOp::Minus => {
                            self.a.alu32_rr(0x29, Reg::Rax, Reg::Rcx); // sub eax, ecx
                            self.a.jcc(0x80, self.bail);
                            self.a.pack_int_from_eax();
                        }
                        ArithOp::Times => {
                            self.a.imul32_rr(Reg::Rax, Reg::Rcx);
                            self.a.jcc(0x80, self.bail);
                            self.a.pack_int_from_eax();
                        }
                        ArithOp::Lt | ArithOp::Gt | ArithOp::Le | ArithOp::Ge => {
                            self.a.alu32_rr(0x39, Reg::Rax, Reg::Rcx); // cmp eax, ecx
                            let cc = match op {
                                ArithOp::Lt => 0x9C,
                                ArithOp::Gt => 0x9F,
                                ArithOp::Le => 0x9E,
                                ArithOp::Ge => 0x9D,
                                _ => unreachable!(),
                            };
                            self.a.setcc_al(cc);
                            self.a.pack_bool_from_al();
                        }
                        ArithOp::Div | ArithOp::Mod | ArithOp::Pow => {
                            let s2 = self.a.save_slots();
                            let sl_p = self.a.alloc_slot();
                            let sl_q = self.a.alloc_slot();
                            self.a.movsxd(Reg::Rax, Reg::Rax);
                            self.a.store_slot(sl_p, Reg::Rax);
                            self.a.movsxd(Reg::Rcx, Reg::Rcx);
                            self.a.store_slot(sl_q, Reg::Rcx);
                            let code = match op {
                                ArithOp::Div => 0,
                                ArithOp::Mod => 1,
                                ArithOp::Pow => 2,
                                _ => unreachable!(),
                            };
                            self.a.call_c(jit_arith_slow as *const () as usize, &[CArg::Imm(code), CArg::Spill(sl_p), CArg::Spill(sl_q)]);
                            self.a.restore_slots(s2);
                            self.a.test_rr(Reg::Rax, Reg::Rax);
                            self.a.jcc(0x84, self.bail); // je bail (0 == UNDEF)
                        }
                        ArithOp::DotDot => {
                            self.a.jmp(self.bail);
                        }
                    }
                }
                FExpr::Not(inner) => {
                    self.emit_expr(inner);
                    self.a.check_tag(Reg::Rax, TAG_BOOL, self.bail);
                    self.a.alu_ri32(6, Reg::Rax, 1); // xor rax, 1
                }
                FExpr::And(items) => {
                    if items.is_empty() {
                        self.a.mov64_imm(Reg::Rax, FlatWord::pack_bool(true).0);
                        return;
                    }
                    let done = self.a.new_label();
                    for (i, it) in items.iter().enumerate() {
                        self.emit_expr(it);
                        self.a.check_tag(Reg::Rax, TAG_BOOL, self.bail);
                        if i + 1 < items.len() {
                            self.a.test_ri8(Reg::Rax, 1);
                            self.a.jcc(0x84, done); // jz done (rax holds TAG_BOOL|0 = false!)
                        }
                    }
                    self.a.bind(done);
                }
                FExpr::Or(items) => {
                    if items.is_empty() {
                        self.a.mov64_imm(Reg::Rax, FlatWord::pack_bool(false).0);
                        return;
                    }
                    let done = self.a.new_label();
                    for (i, it) in items.iter().enumerate() {
                        self.emit_expr(it);
                        self.a.check_tag(Reg::Rax, TAG_BOOL, self.bail);
                        if i + 1 < items.len() {
                            self.a.test_ri8(Reg::Rax, 1);
                            self.a.jcc(0x85, done); // jnz done (rax holds TAG_BOOL|1 = true!)
                        }
                    }
                    self.a.bind(done);
                }
                FExpr::Implies(lhs, rhs) => {
                    let done = self.a.new_label();
                    self.emit_expr(lhs);
                    self.a.check_tag(Reg::Rax, TAG_BOOL, self.bail);
                    self.a.test_ri8(Reg::Rax, 1);
                    let eval_rhs = self.a.new_label();
                    self.a.jcc(0x85, eval_rhs);
                    self.a.mov64_imm(Reg::Rax, FlatWord::pack_bool(true).0);
                    self.a.jmp(done);
                    self.a.bind(eval_rhs);
                    self.emit_expr(rhs);
                    self.a.check_tag(Reg::Rax, TAG_BOOL, self.bail);
                    self.a.bind(done);
                }
                FExpr::Equiv(lhs, rhs) => {
                    let s = self.a.save_slots();
                    let sl = self.a.alloc_slot();
                    self.emit_expr(lhs);
                    self.a.check_tag(Reg::Rax, TAG_BOOL, self.bail);
                    self.a.store_slot(sl, Reg::Rax);
                    self.emit_expr(rhs);
                    self.a.check_tag(Reg::Rax, TAG_BOOL, self.bail);
                    self.a.load_slot(Reg::Rcx, sl);
                    self.a.restore_slots(s);
                    self.a.alu_rr(0x39, Reg::Rax, Reg::Rcx); // cmp rax, rcx (both TAG_BOOL|0..1)
                    self.a.setcc_al(0x94); // sete al
                    self.a.pack_bool_from_al();
                }
                FExpr::Eq(lhs, rhs) | FExpr::Neq(lhs, rhs) => {
                    let neg = matches!(e, FExpr::Neq(..));
                    let s = self.a.save_slots();
                    let sl = self.a.alloc_slot();
                    self.emit_expr(lhs);
                    self.a.store_slot(sl, Reg::Rax);
                    self.emit_expr(rhs);
                    self.a.load_slot(Reg::Rcx, sl);
                    let fast_eq = self.a.new_label();
                    let done = self.a.new_label();
                    self.a.alu_rr(0x39, Reg::Rax, Reg::Rcx);
                    self.a.jcc(0x84, fast_eq);
                    let sl2 = self.a.alloc_slot();
                    self.a.store_slot(sl2, Reg::Rax);
                    self.a.call_c(jit_flat_eq as *const () as usize, &[CArg::Spill(sl), CArg::Spill(sl2)]);
                    self.a.test_rr(Reg::Rax, Reg::Rax);
                    self.a.jcc(0x8C, self.bail); // jl bail (-1)
                    if neg {
                        self.a.alu_ri32(6, Reg::Rax, 1); // xor 1
                    }
                    self.a.mov64_imm(Reg::R11, TAG_BOOL << TAG_SHIFT);
                    self.a.alu_rr(0x09, Reg::Rax, Reg::R11);
                    self.a.jmp(done);
                    self.a.bind(fast_eq);
                    self.a.mov64_imm(Reg::Rax, FlatWord::pack_bool(!neg).0);
                    self.a.bind(done);
                    self.a.restore_slots(s);
                }
                FExpr::If(c, t, f) => {
                    let f_lbl = self.a.new_label();
                    let done = self.a.new_label();
                    self.emit_expr(c);
                    self.a.check_tag(Reg::Rax, TAG_BOOL, self.bail);
                    self.a.test_ri8(Reg::Rax, 1);
                    self.a.jcc(0x84, f_lbl);
                    self.emit_expr(t);
                    self.a.jmp(done);
                    self.a.bind(f_lbl);
                    self.emit_expr(f);
                    self.a.bind(done);
                }
                FExpr::In(l, dom) => {
                    self.emit_expr(l);
                    let idx = self.add_dom(dom);
                    self.a.call_c(jit_in_dom as *const () as usize, &[CArg::Ctx, CArg::Imm(idx as u64), CArg::Rax]);
                    self.a.test_rr(Reg::Rax, Reg::Rax);
                    self.a.jcc(0x8C, self.bail);
                    self.a.mov64_imm(Reg::R11, TAG_BOOL << TAG_SHIFT);
                    self.a.alu_rr(0x09, Reg::Rax, Reg::R11);
                }
                FExpr::InRange(l, pred) => {
                    self.emit_expr(l);
                    self.emit_range_holds_word(pred); // -> rax = TAG_BOOL | 0..1
                }
                FExpr::BitSetSingleton(elem, bid) => {
                    self.emit_expr(elem);
                    self.a.call_c(jit_bset_singleton as *const () as usize, &[CArg::Ctx, CArg::Rax, CArg::Imm(*bid as u64)]);
                    self.a.test_rr(Reg::Rax, Reg::Rax);
                    self.a.jcc(0x84, self.bail);
                }
                FExpr::BitSetCup(a, b, bid) | FExpr::BitSetCap(a, b, bid) | FExpr::BitSetDiff(a, b, bid) => {
                    let s = self.a.save_slots();
                    let sl = self.a.alloc_slot();
                    self.emit_expr(a);
                    self.a.check_bset(Reg::Rax, *bid, self.bail);
                    self.a.store_slot(sl, Reg::Rax);
                    self.emit_expr(b);
                    self.a.check_bset(Reg::Rax, *bid, self.bail);
                    self.a.load_slot(Reg::Rcx, sl);
                    self.a.restore_slots(s);
                    match e {
                        FExpr::BitSetCup(..) => self.a.alu_rr(0x09, Reg::Rax, Reg::Rcx), // rax = b | a
                        FExpr::BitSetCap(..) => self.a.alu_rr(0x21, Reg::Rax, Reg::Rcx), // rax = b & a
                        FExpr::BitSetDiff(..) => {
                            // rcx & !rax, keep upper 16 bits from rcx
                            self.a.mov64_imm(Reg::R11, 0x0000_FFFF_FFFF_FFFF);
                            self.a.alu_rr(0x21, Reg::Rax, Reg::R11);
                            self.a.rex(true, Reg::Rax, Reg::Rax, Reg::Rax);
                            self.a.emit(0xF7);
                            self.a.emit(0xD0); // not rax
                            self.a.alu_rr(0x21, Reg::Rax, Reg::Rcx); // rax = a & ~b_bits
                        }
                        _ => unreachable!(),
                    }
                }
                FExpr::BitSetCard(inner) => {
                    self.emit_expr(inner);
                    self.a.check_tag(Reg::Rax, TAG_BSET, self.bail);
                    self.a.mov64_imm(Reg::R11, 0x0000_FFFF_FFFF_FFFF);
                    self.a.alu_rr(0x21, Reg::Rax, Reg::R11);
                    self.emit_popcnt48_eax();
                    self.a.pack_int_from_eax();
                }
                FExpr::LetLocal { local, val, body } => {
                    self.emit_expr(val);
                    self.a.mov_mr(Reg::R14, (*local as i32) * 8, Reg::Rax);
                    self.emit_expr(body);
                }
                FExpr::Forall { .. }
                | FExpr::Exists { .. }
                | FExpr::FilterCard { .. }
                | FExpr::FoldSum { .. }
                | FExpr::AllInRange { .. }
                | FExpr::RcdFieldsCheck { .. } => {
                    let idx = self.add_fallback_expr(e);
                    self.a.call_c(jit_eval_fexpr as *const () as usize, &[CArg::Ctx, CArg::Imm(idx as u64)]);
                    self.a.test_rr(Reg::Rax, Reg::Rax);
                    self.a.jcc(0x84, self.bail);
                }
            }
        }

        fn emit_check_assigned(&mut self, var: u8) {
            let s = self.a.save_slots();
            let sl = self.a.alloc_slot();
            self.a.store_slot(sl, Reg::Rax);
            self.a.mov_rm(Reg::R11, Reg::R15, OFF_ASSIGNED);
            self.a.mov64_imm(Reg::Rax, 1u64 << var);
            self.a.test_rr(Reg::R11, Reg::Rax);
            self.a.jcc(0x84, self.bail);
            self.a.load_slot(Reg::Rax, sl);
            self.a.restore_slots(s);
        }

        /// Consumes key in `RAX`, returns 0-based slot position in `RAX`, or jumps to `self.bail`.
        fn emit_dom_pos(&mut self, dom_idx: u16) {
            match &self.prog.doms[dom_idx as usize] {
                DomSpec::Tuple1(len) => {
                    self.a.check_tag(Reg::Rax, TAG_INT, self.bail);
                    self.a.movsxd(Reg::Rax, Reg::Rax);
                    self.a.alu_ri32(5, Reg::Rax, 1); // rax = i - 1
                    self.a.jcc(0x8C, self.bail);     // jl bail (< 0)
                    self.a.mov64_imm(Reg::R11, *len as u64);
                    self.a.alu_rr(0x39, Reg::Rax, Reg::R11);
                    self.a.jcc(0x8D, self.bail);     // jge bail (>= len)
                }
                DomSpec::IntRange { lo, len } => {
                    self.a.check_tag(Reg::Rax, TAG_INT, self.bail);
                    self.a.movsxd(Reg::Rax, Reg::Rax);
                    self.a.mov64_imm(Reg::R11, *lo as i64 as u64);
                    self.a.alu_rr(0x29, Reg::Rax, Reg::R11); // rax = k - lo
                    self.a.jcc(0x8C, self.bail);
                    self.a.mov64_imm(Reg::R11, *len as u64);
                    self.a.alu_rr(0x39, Reg::Rax, Reg::R11);
                    self.a.jcc(0x8D, self.bail);
                }
                DomSpec::StrDom { .. } | DomSpec::ModelDom { .. } => {
                    self.a.call_c(jit_dom_lookup as *const () as usize, &[CArg::Ctx, CArg::Imm(dom_idx as u64), CArg::Rax]);
                    self.a.test_rr(Reg::Rax, Reg::Rax);
                    self.a.jcc(0x8C, self.bail); // jl bail (< 0)
                }
            }
        }

        fn emit_range_holds_word(&mut self, pred: &RangePred) {
            match pred {
                RangePred::Bool => {
                    self.a.shr_imm(Reg::Rax, TAG_SHIFT as u8);
                    self.a.alu32_ri32(7, Reg::Rax, TAG_BOOL as i32);
                    self.a.setcc_al(0x94);
                    self.a.pack_bool_from_al();
                }
                RangePred::Int => {
                    self.a.shr_imm(Reg::Rax, TAG_SHIFT as u8);
                    self.a.alu32_ri32(7, Reg::Rax, TAG_INT as i32);
                    self.a.setcc_al(0x94);
                    self.a.pack_bool_from_al();
                }
                RangePred::Nat => {
                    let not_int = self.a.new_label();
                    let done = self.a.new_label();
                    self.a.mov_rr(Reg::R11, Reg::Rax);
                    self.a.shr_imm(Reg::R11, TAG_SHIFT as u8);
                    self.a.alu32_ri32(7, Reg::R11, TAG_INT as i32);
                    self.a.jcc(0x85, not_int);
                    self.a.alu32_ri32(7, Reg::Rax, 0);
                    self.a.setcc_al(0x9D); // setge al
                    self.a.pack_bool_from_al();
                    self.a.jmp(done);
                    self.a.bind(not_int);
                    self.a.mov64_imm(Reg::Rax, FlatWord::pack_bool(false).0);
                    self.a.bind(done);
                }
                RangePred::IntRange(lo, hi) => {
                    self.a.check_tag(Reg::Rax, TAG_INT, self.bail);
                    self.a.movsxd(Reg::Rax, Reg::Rax);
                    let fail = self.a.new_label();
                    let done = self.a.new_label();
                    self.a.mov64_imm(Reg::R11, *lo as i64 as u64);
                    self.a.alu_rr(0x39, Reg::Rax, Reg::R11);
                    self.a.jcc(0x8C, fail);
                    self.a.mov64_imm(Reg::R11, *hi as i64 as u64);
                    self.a.alu_rr(0x39, Reg::Rax, Reg::R11);
                    self.a.jcc(0x8F, fail);
                    self.a.mov64_imm(Reg::Rax, FlatWord::pack_bool(true).0);
                    self.a.jmp(done);
                    self.a.bind(fail);
                    self.a.mov64_imm(Reg::Rax, FlatWord::pack_bool(false).0);
                    self.a.bind(done);
                }
                RangePred::BitSet { base_id, allowed_mask, non_empty } => {
                    self.a.check_bset(Reg::Rax, *base_id, self.bail);
                    self.a.mov64_imm(Reg::R11, 0x0000_FFFF_FFFF_FFFF);
                    self.a.alu_rr(0x21, Reg::Rax, Reg::R11);
                    let fail = self.a.new_label();
                    let done = self.a.new_label();
                    if *non_empty {
                        self.a.test_rr(Reg::Rax, Reg::Rax);
                        self.a.jcc(0x84, fail);
                    }
                    self.a.mov64_imm(Reg::R11, !*allowed_mask);
                    self.a.test_rr(Reg::Rax, Reg::R11);
                    self.a.jcc(0x85, fail);
                    self.a.mov64_imm(Reg::Rax, FlatWord::pack_bool(true).0);
                    self.a.jmp(done);
                    self.a.bind(fail);
                    self.a.mov64_imm(Reg::Rax, FlatWord::pack_bool(false).0);
                    self.a.bind(done);
                }
                RangePred::ConstSet(_) => {
                    let id = self.add_range_pred(pred);
                    self.a.call_c(jit_range_holds as *const () as usize, &[CArg::Ctx, CArg::Imm(id as u64), CArg::Rax]);
                    self.a.test_rr(Reg::Rax, Reg::Rax);
                    self.a.jcc(0x8C, self.bail);
                    self.a.mov64_imm(Reg::R11, TAG_BOOL << TAG_SHIFT);
                    self.a.alu_rr(0x09, Reg::Rax, Reg::R11);
                }
            }
        }

        /// SWAR popcount on 48-bit value in RAX -> EAX (baseline x86-64, no SSE4.2 POPCNT required).
        fn emit_popcnt48_eax(&mut self) {
            // x = x - ((x >> 1) & 0x5555555555555555)
            // x = (x & 0x3333333333333333) + ((x >> 2) & 0x3333333333333333)
            // x = (x + (x >> 4)) & 0x0f0f0f0f0f0f0f0f
            // (x * 0x0101010101010101) >> 56
            self.a.mov_rr(Reg::Rcx, Reg::Rax);
            self.a.shr_imm(Reg::Rcx, 1);
            self.a.mov64_imm(Reg::R11, 0x5555_5555_5555_5555);
            self.a.alu_rr(0x21, Reg::Rcx, Reg::R11);
            self.a.alu_rr(0x29, Reg::Rax, Reg::Rcx);

            self.a.mov_rr(Reg::Rcx, Reg::Rax);
            self.a.shr_imm(Reg::Rcx, 2);
            self.a.mov64_imm(Reg::R11, 0x3333_3333_3333_3333);
            self.a.alu_rr(0x21, Reg::Rax, Reg::R11);
            self.a.alu_rr(0x21, Reg::Rcx, Reg::R11);
            self.a.alu_rr(0x01, Reg::Rax, Reg::Rcx);

            self.a.mov_rr(Reg::Rcx, Reg::Rax);
            self.a.shr_imm(Reg::Rcx, 4);
            self.a.alu_rr(0x01, Reg::Rax, Reg::Rcx);
            self.a.mov64_imm(Reg::R11, 0x0F0F_0F0F_0F0F_0F0F);
            self.a.alu_rr(0x21, Reg::Rax, Reg::R11);

            self.a.mov64_imm(Reg::R11, 0x0101_0101_0101_0101);
            self.a.imul_rr(Reg::Rax, Reg::R11);
            self.a.shr_imm(Reg::Rax, 56);
        }

        // -------------------------------------------------------------------------------------- Actions

        fn act_can_branch(act: &FAct) -> bool {
            match act {
                FAct::Choice(_) | FAct::Switch { .. } | FAct::Exists { .. } | FAct::If(..) => true,
                FAct::Seq(items) => items.iter().any(Self::act_can_branch),
                FAct::LetLocal { body, .. } => Self::act_can_branch(body),
                _ => false,
            }
        }

        fn emit_leaf_call(&mut self, tail_sub: Option<Label>) {
            match tail_sub {
                Some(lbl) => self.a.call_lbl(lbl),
                None => {
                    self.a.call_c(jit_emit_succ as *const () as usize, &[CArg::Ctx]);
                    self.a.test_rr(Reg::Rax, Reg::Rax);
                    self.a.jcc(0x8C, self.bail);
                }
            }
        }

        fn emit_act(&mut self, act: &FAct, tail_sub: Option<Label>) {
            match act {
                FAct::Guard(e) => {
                    self.emit_expr(e);
                    self.a.check_tag(Reg::Rax, TAG_BOOL, self.bail);
                    let skip = self.a.new_label();
                    self.a.test_ri8(Reg::Rax, 1);
                    self.a.jcc(0x84, skip);
                    self.emit_leaf_call(tail_sub);
                    self.a.bind(skip);
                }
                FAct::Seq(items) => {
                    if items.is_empty() {
                        self.emit_leaf_call(tail_sub);
                    } else if !items[..items.len() - 1].iter().any(Self::act_can_branch) && tail_sub.is_none() {
                        // Linearize purely straight-line sequences without creating tail subroutines
                        self.emit_seq_linear(items, 0, None);
                    } else if tail_sub.is_none() {
                        self.emit_seq_from(items, 0, None);
                    } else {
                        // Inner subroutine has its own non-empty outer `tail_sub`: invoke outer tail at end of `items`
                        self.emit_seq_from(items, 0, tail_sub);
                    }
                }
                FAct::Choice(items) => {
                    for it in items.iter() {
                        self.emit_act(it, tail_sub);
                    }
                }
                FAct::Switch { discr, arms } => {
                    let sl = self.a.alloc_slot();
                    self.emit_expr(discr);
                    self.a.store_slot(sl, Reg::Rax);
                    let done = self.a.new_label();
                    for (k, arm) in arms.iter() {
                        let next_arm = self.a.new_label();
                        let run_arm = self.a.new_label();
                        self.a.load_slot(Reg::Rax, sl);
                        self.a.mov64_imm(Reg::Rcx, k.0);
                        self.a.alu_rr(0x39, Reg::Rax, Reg::Rcx);
                        self.a.jcc(0x84, run_arm);
                        self.a.call_c(jit_flat_eq as *const () as usize, &[CArg::Rax, CArg::Imm(k.0)]);
                        self.a.test_rr(Reg::Rax, Reg::Rax);
                        self.a.jcc(0x8C, self.bail);
                        self.a.jcc(0x84, next_arm);
                        self.a.bind(run_arm);
                        self.emit_act(arm, tail_sub);
                        self.a.jmp(done);
                        self.a.bind(next_arm);
                    }
                    self.a.bind(done);
                }
                FAct::If(c, t, f) => {
                    let f_lbl = self.a.new_label();
                    let done = self.a.new_label();
                    self.emit_expr(c);
                    self.a.check_tag(Reg::Rax, TAG_BOOL, self.bail);
                    self.a.test_ri8(Reg::Rax, 1);
                    self.a.jcc(0x84, f_lbl);
                    self.emit_act(t, tail_sub);
                    self.a.jmp(done);
                    self.a.bind(f_lbl);
                    self.emit_act(f, tail_sub);
                    self.a.bind(done);
                }
                FAct::Exists { local, dom, body } => {
                    self.emit_for_dom_act(dom, *local, &mut |this| {
                        this.emit_act(body, tail_sub);
                    });
                }
                FAct::Unchanged(mask) => {
                    let sl_assigned = self.a.alloc_slot();
                    self.a.mov_rm(Reg::Rax, Reg::R15, OFF_ASSIGNED);
                    self.a.store_slot(sl_assigned, Reg::Rax);
                    self.a.mov64_imm(Reg::Rcx, *mask);
                    self.a.alu_rr(0x21, Reg::Rcx, Reg::Rax); // rcx = assigned & mask
                    let no_overlap = self.a.new_label();
                    let done = self.a.new_label();
                    self.a.test_rr(Reg::Rcx, Reg::Rcx);
                    self.a.jcc(0x84, no_overlap);
                    self.a.mov_rr(Reg::Rax, Reg::Rcx);
                    self.a.call_c(jit_unchanged_check as *const () as usize, &[CArg::Ctx, CArg::Rax]);
                    self.a.test_rr(Reg::Rax, Reg::Rax);
                    self.a.jcc(0x84, done);
                    self.a.bind(no_overlap);
                    self.a.load_slot(Reg::Rax, sl_assigned);
                    self.a.mov64_imm(Reg::Rcx, *mask);
                    self.a.alu_rr(0x09, Reg::Rax, Reg::Rcx);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rax);
                    self.emit_leaf_call(tail_sub);
                    self.a.load_slot(Reg::Rax, sl_assigned);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rax);
                    self.a.bind(done);
                }
                FAct::AssignScalar { var, offset, val, expect_bset } => {
                    self.emit_expr(val);
                    self.emit_expect_word(*expect_bset);
                    let sl_nv = self.a.alloc_slot();
                    self.a.store_slot(sl_nv, Reg::Rax);

                    let bit = 1u64 << *var;
                    let off_bytes = (*offset as i32) * 8;
                    let already = self.a.new_label();
                    let done = self.a.new_label();
                    let sl_assigned = self.a.alloc_slot();
                    let sl_dirty = self.a.alloc_slot();
                    let sl_old = self.a.alloc_slot();

                    self.a.mov_rm(Reg::Rax, Reg::R15, OFF_ASSIGNED);
                    self.a.store_slot(sl_assigned, Reg::Rax);
                    self.a.mov64_imm(Reg::Rcx, bit);
                    self.a.test_rr(Reg::Rax, Reg::Rcx);
                    self.a.jcc(0x85, already);

                    // Unassigned fast path
                    self.a.mov_rm(Reg::Rax, Reg::R15, OFF_DIRTY);
                    self.a.store_slot(sl_dirty, Reg::Rax);
                    self.a.mov_rm(Reg::Rcx, Reg::R13, off_bytes); // old = next[off]
                    self.a.store_slot(sl_old, Reg::Rcx);
                    self.a.load_slot(Reg::Rdx, sl_nv);
                    self.a.mov_mr(Reg::R13, off_bytes, Reg::Rdx); // next[off] = nv

                    self.a.load_slot(Reg::Rax, sl_assigned);
                    self.a.mov64_imm(Reg::R11, bit);
                    self.a.alu_rr(0x09, Reg::Rax, Reg::R11);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rax);

                    let same_val = self.a.new_label();
                    self.a.alu_rr(0x39, Reg::Rdx, Reg::Rcx);
                    self.a.jcc(0x84, same_val);
                    self.a.load_slot(Reg::Rax, sl_dirty);
                    self.a.alu_rr(0x09, Reg::Rax, Reg::R11);
                    self.a.mov_mr(Reg::R15, OFF_DIRTY, Reg::Rax);
                    self.a.bind(same_val);

                    self.emit_leaf_call(tail_sub);

                    // Rollback next[off], assigned, dirty
                    self.a.load_slot(Reg::Rcx, sl_old);
                    self.a.mov_mr(Reg::R13, off_bytes, Reg::Rcx);
                    self.a.load_slot(Reg::Rax, sl_assigned);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rax);
                    self.a.load_slot(Reg::Rax, sl_dirty);
                    self.a.mov_mr(Reg::R15, OFF_DIRTY, Reg::Rax);
                    self.a.jmp(done);

                    // Already assigned: check flat_eq(next[off], nv)
                    self.a.bind(already);
                    self.a.mov_rm(Reg::Rcx, Reg::R13, off_bytes);
                    self.a.load_slot(Reg::Rdx, sl_nv);
                    let eq_ok = self.a.new_label();
                    self.a.alu_rr(0x39, Reg::Rcx, Reg::Rdx);
                    self.a.jcc(0x84, eq_ok);
                    let sl_cur = self.a.alloc_slot();
                    self.a.store_slot(sl_cur, Reg::Rcx);
                    self.a.call_c(jit_flat_eq as *const () as usize, &[CArg::Spill(sl_cur), CArg::Spill(sl_nv)]);
                    self.a.test_rr(Reg::Rax, Reg::Rax);
                    self.a.jcc(0x8C, self.bail);
                    self.a.jcc(0x84, done);
                    self.a.bind(eq_ok);
                    self.emit_leaf_call(tail_sub);

                    self.a.bind(done);
                }
                FAct::AssignRecord { var, offset, fields, expect_bsets } => {
                    if fields.len() > MAX_ASSIGN_RECORD_FIELDS {
                        self.a.jmp(self.bail);
                        return;
                    }
                    let bit = 1u64 << *var;
                    let sl_assigned = self.a.alloc_slot();
                    let sl_dirty = self.a.alloc_slot();
                    self.a.mov_rm(Reg::Rax, Reg::R15, OFF_ASSIGNED);
                    self.a.store_slot(sl_assigned, Reg::Rax);
                    self.a.mov64_imm(Reg::R11, bit);
                    self.a.test_rr(Reg::Rax, Reg::R11);
                    self.a.jcc(0x85, self.bail);

                    let mut new_slots = Vec::with_capacity(fields.len());
                    for (fx, exp) in fields.iter().zip(expect_bsets.iter()) {
                        self.emit_expr(fx);
                        self.emit_expect_word(*exp);
                        let sl = self.a.alloc_slot();
                        self.a.store_slot(sl, Reg::Rax);
                        new_slots.push(sl);
                    }
                    let mut old_slots = Vec::with_capacity(fields.len());
                    for i in 0..fields.len() {
                        let sl = self.a.alloc_slot();
                        let off_b = ((*offset as i32) + (i as i32)) * 8;
                        self.a.mov_rm(Reg::Rcx, Reg::R13, off_b);
                        self.a.store_slot(sl, Reg::Rcx);
                        old_slots.push(sl);
                    }
                    self.a.mov_rm(Reg::Rdx, Reg::R15, OFF_DIRTY);
                    self.a.store_slot(sl_dirty, Reg::Rdx);
                    self.a.mov32_imm(Reg::Rcx, 0); // changed = 0
                    for i in 0..fields.len() {
                        let off_b = ((*offset as i32) + (i as i32)) * 8;
                        self.a.load_slot(Reg::Rax, new_slots[i]);
                        self.a.load_slot(Reg::R11, old_slots[i]);
                        self.a.mov_mr(Reg::R13, off_b, Reg::Rax);
                        let same = self.a.new_label();
                        self.a.alu_rr(0x39, Reg::Rax, Reg::R11);
                        self.a.jcc(0x84, same);
                        self.a.mov32_imm(Reg::Rcx, 1);
                        self.a.bind(same);
                    }
                    self.a.load_slot(Reg::Rax, sl_assigned);
                    self.a.mov64_imm(Reg::R11, bit);
                    self.a.alu_rr(0x09, Reg::Rax, Reg::R11);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rax);

                    let no_chg = self.a.new_label();
                    self.a.test_rr(Reg::Rcx, Reg::Rcx);
                    self.a.jcc(0x84, no_chg);
                    self.a.load_slot(Reg::Rax, sl_dirty);
                    self.a.alu_rr(0x09, Reg::Rax, Reg::R11);
                    self.a.mov_mr(Reg::R15, OFF_DIRTY, Reg::Rax);
                    self.a.bind(no_chg);

                    self.emit_leaf_call(tail_sub);

                    for (i, sl) in old_slots.iter().enumerate() {
                        let off_b = ((*offset as i32) + (i as i32)) * 8;
                        self.a.load_slot(Reg::Rax, *sl);
                        self.a.mov_mr(Reg::R13, off_b, Reg::Rax);
                    }
                    self.a.load_slot(Reg::Rax, sl_assigned);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rax);
                    self.a.load_slot(Reg::Rax, sl_dirty);
                    self.a.mov_mr(Reg::R15, OFF_DIRTY, Reg::Rax);
                }
                FAct::AssignExcept1 { var, offset, dom_idx, idx, val, at_local, expect_bset } => {
                    let bit = 1u64 << *var;
                    let sl_assigned = self.a.alloc_slot();
                    let sl_dirty = self.a.alloc_slot();
                    let sl_addr = self.a.alloc_slot();
                    let sl_old = self.a.alloc_slot();

                    self.a.mov_rm(Reg::Rax, Reg::R15, OFF_ASSIGNED);
                    self.a.store_slot(sl_assigned, Reg::Rax);
                    self.a.mov64_imm(Reg::R11, bit);
                    self.a.test_rr(Reg::Rax, Reg::R11);
                    self.a.jcc(0x85, self.bail);

                    self.emit_expr(idx);
                    self.emit_dom_pos(*dom_idx);
                    self.a.alu_ri32(0, Reg::Rax, *offset as i32); // addr
                    self.a.store_slot(sl_addr, Reg::Rax);
                    self.a.mov_rm_idx8(Reg::Rcx, Reg::R13, Reg::Rax); // old = next[addr]
                    self.a.store_slot(sl_old, Reg::Rcx);
                    if let Some(al) = at_local {
                        self.a.mov_mr(Reg::R14, (*al as i32) * 8, Reg::Rcx);
                    }

                    self.emit_expr(val);
                    self.emit_expect_word(*expect_bset);
                    self.a.mov_rm(Reg::Rdx, Reg::R15, OFF_DIRTY);
                    self.a.store_slot(sl_dirty, Reg::Rdx);
                    self.a.load_slot(Reg::Rcx, sl_addr);
                    self.a.mov_mr_idx8(Reg::R13, Reg::Rcx, Reg::Rax); // next[addr] = nv

                    self.a.load_slot(Reg::Rdx, sl_assigned);
                    self.a.mov64_imm(Reg::R11, bit);
                    self.a.alu_rr(0x09, Reg::Rdx, Reg::R11);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rdx);

                    self.a.load_slot(Reg::Rcx, sl_old);
                    let same = self.a.new_label();
                    self.a.alu_rr(0x39, Reg::Rax, Reg::Rcx);
                    self.a.jcc(0x84, same);
                    self.a.load_slot(Reg::Rdx, sl_dirty);
                    self.a.alu_rr(0x09, Reg::Rdx, Reg::R11);
                    self.a.mov_mr(Reg::R15, OFF_DIRTY, Reg::Rdx);
                    self.a.bind(same);

                    self.emit_leaf_call(tail_sub);

                    self.a.load_slot(Reg::Rcx, sl_addr);
                    self.a.load_slot(Reg::Rax, sl_old);
                    self.a.mov_mr_idx8(Reg::R13, Reg::Rcx, Reg::Rax);
                    self.a.load_slot(Reg::Rax, sl_assigned);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rax);
                    self.a.load_slot(Reg::Rax, sl_dirty);
                    self.a.mov_mr(Reg::R15, OFF_DIRTY, Reg::Rax);
                }
                FAct::AssignExcept2 { var, offset, dom1_idx, dom2_idx, stride, idx1, idx2, val, at_local, expect_bset } => {
                    let bit = 1u64 << *var;
                    let sl_assigned = self.a.alloc_slot();
                    let sl_dirty = self.a.alloc_slot();
                    let sl_addr = self.a.alloc_slot();
                    let sl_old = self.a.alloc_slot();

                    self.a.mov_rm(Reg::Rax, Reg::R15, OFF_ASSIGNED);
                    self.a.store_slot(sl_assigned, Reg::Rax);
                    self.a.mov64_imm(Reg::R11, bit);
                    self.a.test_rr(Reg::Rax, Reg::R11);
                    self.a.jcc(0x85, self.bail);

                    self.emit_expr(idx1);
                    self.emit_dom_pos(*dom1_idx);
                    self.a.mov64_imm(Reg::R11, *stride as u64);
                    self.a.imul_rr(Reg::Rax, Reg::R11);
                    self.a.alu_ri32(0, Reg::Rax, *offset as i32);
                    self.a.store_slot(sl_addr, Reg::Rax);

                    self.emit_expr(idx2);
                    self.emit_dom_pos(*dom2_idx);
                    self.a.load_slot(Reg::R11, sl_addr);
                    self.a.alu_rr(0x01, Reg::Rax, Reg::R11);
                    self.a.store_slot(sl_addr, Reg::Rax);

                    self.a.mov_rm_idx8(Reg::Rcx, Reg::R13, Reg::Rax);
                    self.a.store_slot(sl_old, Reg::Rcx);
                    if let Some(al) = at_local {
                        self.a.mov_mr(Reg::R14, (*al as i32) * 8, Reg::Rcx);
                    }

                    self.emit_expr(val);
                    self.emit_expect_word(*expect_bset);
                    self.a.mov_rm(Reg::Rdx, Reg::R15, OFF_DIRTY);
                    self.a.store_slot(sl_dirty, Reg::Rdx);
                    self.a.load_slot(Reg::Rcx, sl_addr);
                    self.a.mov_mr_idx8(Reg::R13, Reg::Rcx, Reg::Rax);

                    self.a.load_slot(Reg::Rdx, sl_assigned);
                    self.a.mov64_imm(Reg::R11, bit);
                    self.a.alu_rr(0x09, Reg::Rdx, Reg::R11);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rdx);

                    self.a.load_slot(Reg::Rcx, sl_old);
                    let same = self.a.new_label();
                    self.a.alu_rr(0x39, Reg::Rax, Reg::Rcx);
                    self.a.jcc(0x84, same);
                    self.a.load_slot(Reg::Rdx, sl_dirty);
                    self.a.alu_rr(0x09, Reg::Rdx, Reg::R11);
                    self.a.mov_mr(Reg::R15, OFF_DIRTY, Reg::Rdx);
                    self.a.bind(same);

                    self.emit_leaf_call(tail_sub);

                    self.a.load_slot(Reg::Rcx, sl_addr);
                    self.a.load_slot(Reg::Rax, sl_old);
                    self.a.mov_mr_idx8(Reg::R13, Reg::Rcx, Reg::Rax);
                    self.a.load_slot(Reg::Rax, sl_assigned);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rax);
                    self.a.load_slot(Reg::Rax, sl_dirty);
                    self.a.mov_mr(Reg::R15, OFF_DIRTY, Reg::Rax);
                }
                FAct::LetLocal { local, val, body } => {
                    self.emit_expr(val);
                    self.a.mov_mr(Reg::R14, (*local as i32) * 8, Reg::Rax);
                    self.emit_act(body, tail_sub);
                }
            }
        }

        fn emit_expect_word(&mut self, expect_bset: Option<u16>) {
            match expect_bset {
                Some(bid) => self.a.check_bset(Reg::Rax, bid, self.bail),
                None => {
                    self.a.mov_rr(Reg::R11, Reg::Rax);
                    self.a.shr_imm(Reg::R11, TAG_SHIFT as u8);
                    self.a.alu32_ri32(7, Reg::R11, TAG_BSET as i32);
                    self.a.jcc(0x84, self.bail);
                    self.a.alu32_ri32(7, Reg::R11, TAG_UNDEF as i32);
                    self.a.jcc(0x84, self.bail);
                }
            }
        }

        fn emit_seq_linear(&mut self, items: &[FAct], idx: usize, tail_sub: Option<Label>) {
            if idx + 1 == items.len() {
                self.emit_act(&items[idx], tail_sub);
                return;
            }
            let done = self.a.new_label();
            match &items[idx] {
                FAct::Guard(e) => {
                    self.emit_expr(e);
                    self.a.check_tag(Reg::Rax, TAG_BOOL, self.bail);
                    self.a.test_ri8(Reg::Rax, 1);
                    self.a.jcc(0x84, done);
                    self.emit_seq_linear(items, idx + 1, tail_sub);
                }
                FAct::Unchanged(mask) => {
                    let sl_assigned = self.a.alloc_slot();
                    self.a.mov_rm(Reg::Rax, Reg::R15, OFF_ASSIGNED);
                    self.a.store_slot(sl_assigned, Reg::Rax);
                    self.a.mov64_imm(Reg::Rcx, *mask);
                    self.a.alu_rr(0x21, Reg::Rcx, Reg::Rax);
                    let no_overlap = self.a.new_label();
                    self.a.test_rr(Reg::Rcx, Reg::Rcx);
                    self.a.jcc(0x84, no_overlap);
                    self.a.mov_rr(Reg::Rax, Reg::Rcx);
                    self.a.call_c(jit_unchanged_check as *const () as usize, &[CArg::Ctx, CArg::Rax]);
                    self.a.test_rr(Reg::Rax, Reg::Rax);
                    self.a.jcc(0x84, done);
                    self.a.bind(no_overlap);
                    self.a.load_slot(Reg::Rax, sl_assigned);
                    self.a.mov64_imm(Reg::Rcx, *mask);
                    self.a.alu_rr(0x09, Reg::Rax, Reg::Rcx);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rax);
                    self.emit_seq_linear(items, idx + 1, tail_sub);
                    self.a.load_slot(Reg::Rax, sl_assigned);
                    self.a.mov_mr(Reg::R15, OFF_ASSIGNED, Reg::Rax);
                }
                FAct::LetLocal { local, val, body } => {
                    self.emit_expr(val);
                    self.a.mov_mr(Reg::R14, (*local as i32) * 8, Reg::Rax);
                    let mut chained = Vec::with_capacity(items.len() - idx);
                    chained.push((**body).clone());
                    chained.extend(items[idx + 1..].iter().cloned());
                    self.emit_seq_linear(&chained, 0, tail_sub);
                }
                other => {
                    let sub_lbl = self.a.new_label();
                    self.subs.push(SubTask {
                        label: sub_lbl,
                        tail_idx: idx + 1,
                        items: items.to_vec(),
                        outer_tail: tail_sub,
                    });
                    self.emit_act(other, Some(sub_lbl));
                }
            }
            self.a.bind(done);
        }

        fn emit_seq_from(&mut self, items: &[FAct], idx: usize, outer_tail: Option<Label>) {
            if idx + 1 == items.len() {
                self.emit_act(&items[idx], outer_tail);
                return;
            }
            let sub_lbl = self.a.new_label();
            self.subs.push(SubTask {
                label: sub_lbl,
                tail_idx: idx + 1,
                items: items.to_vec(),
                outer_tail,
            });
            self.emit_act(&items[idx], Some(sub_lbl));
        }

        fn emit_for_dom_act(&mut self, dom: &FDom, local: u16, body: &mut dyn FnMut(&mut Self)) {
            match dom {
                FDom::ConstList(words) => {
                    if words.is_empty() {
                        return;
                    }
                    let id = self.add_word_list(words);
                    let sl_ptr = self.a.alloc_slot();
                    let sl_i = self.a.alloc_slot();
                    self.emit_for_const_list(id, words.len(), None, local, sl_ptr, sl_i, body);
                }
                FDom::ConstListExcept(words, exc_expr) => {
                    if words.is_empty() {
                        return;
                    }
                    let id = self.add_word_list(words);
                    let sl_exc = self.a.alloc_slot();
                    let sl_ptr = self.a.alloc_slot();
                    let sl_i = self.a.alloc_slot();
                    self.emit_expr(exc_expr);
                    self.a.store_slot(sl_exc, Reg::Rax);
                    self.emit_for_const_list(id, words.len(), Some(sl_exc), local, sl_ptr, sl_i, body);
                }
                FDom::IntRange { lo, hi } => {
                    if *hi < *lo {
                        return;
                    }
                    let sl_i = self.a.alloc_slot();
                    self.a.mov64_imm(Reg::Rax, *lo as i64 as u64);
                    self.a.store_slot(sl_i, Reg::Rax);
                    let lp = self.a.new_label();
                    let done = self.a.new_label();
                    self.a.bind(lp);
                    self.a.load_slot(Reg::Rax, sl_i);
                    self.a.mov32_rr(Reg::Rax, Reg::Rax);
                    self.a.mov64_imm(Reg::R11, TAG_INT << TAG_SHIFT);
                    self.a.alu_rr(0x09, Reg::Rax, Reg::R11);
                    self.a.mov_mr(Reg::R14, (local as i32) * 8, Reg::Rax);
                    body(self);
                    self.a.load_slot(Reg::Rax, sl_i);
                    self.a.mov64_imm(Reg::R11, *hi as i64 as u64);
                    self.a.alu_rr(0x39, Reg::Rax, Reg::R11);
                    self.a.jcc(0x8D, done);
                    self.a.alu_ri32(0, Reg::Rax, 1);
                    self.a.store_slot(sl_i, Reg::Rax);
                    self.a.jmp(lp);
                    self.a.bind(done);
                }
                FDom::BitSetExpr { expr, base_id } => {
                    let sl_mask = self.a.alloc_slot();
                    let sl_base = self.a.alloc_slot();
                    self.emit_expr(expr);
                    self.a.check_bset(Reg::Rax, *base_id, self.bail);
                    self.a.mov64_imm(Reg::R11, 0x0000_FFFF_FFFF_FFFF);
                    self.a.alu_rr(0x21, Reg::Rax, Reg::R11);
                    self.a.store_slot(sl_mask, Reg::Rax);
                    self.a.call_c(jit_bset_base_ptr as *const () as usize, &[CArg::Ctx, CArg::Imm(*base_id as u64)]);
                    self.a.store_slot(sl_base, Reg::Rax);

                    let lp = self.a.new_label();
                    let done = self.a.new_label();
                    self.a.bind(lp);
                    self.a.load_slot(Reg::Rax, sl_mask);
                    self.a.test_rr(Reg::Rax, Reg::Rax);
                    self.a.jcc(0x84, done);
                    self.a.bsf(Reg::Rcx, Reg::Rax);
                    self.a.mov_rr(Reg::R11, Reg::Rax);
                    self.a.alu_ri32(5, Reg::R11, 1);
                    self.a.alu_rr(0x21, Reg::Rax, Reg::R11);
                    self.a.store_slot(sl_mask, Reg::Rax);
                    self.a.load_slot(Reg::Rdx, sl_base);
                    self.a.mov_rm_idx8(Reg::Rax, Reg::Rdx, Reg::Rcx);
                    self.a.mov_mr(Reg::R14, (local as i32) * 8, Reg::Rax);
                    body(self);
                    self.a.jmp(lp);
                    self.a.bind(done);
                }
                FDom::Filtered { base, local: pred_l, pred } => {
                    self.emit_for_dom_act(base, *pred_l, &mut |this| {
                        this.emit_expr(pred);
                        this.a.check_tag(Reg::Rax, TAG_BOOL, this.bail);
                        let skip = this.a.new_label();
                        this.a.test_ri8(Reg::Rax, 1);
                        this.a.jcc(0x84, skip);
                        this.a.mov_rm(Reg::Rcx, Reg::R14, (*pred_l as i32) * 8);
                        this.a.mov_mr(Reg::R14, (local as i32) * 8, Reg::Rcx);
                        body(this);
                        this.a.bind(skip);
                    });
                }
            }
        }

        fn emit_for_const_list(
            &mut self,
            list_id: u32,
            len: usize,
            exc_slot: Option<u32>,
            local: u16,
            sl_ptr: u32,
            sl_i: u32,
            body: &mut dyn FnMut(&mut Self),
        ) {
            self.a.call_c(jit_word_list_ptr_only as *const () as usize, &[CArg::Ctx, CArg::Imm(list_id as u64)]);
            self.a.store_slot(sl_ptr, Reg::Rax);
            self.a.mov32_imm(Reg::Rax, 0);
            self.a.store_slot(sl_i, Reg::Rax);

            let lp = self.a.new_label();
            let next_it = self.a.new_label();
            let done = self.a.new_label();
            self.a.bind(lp);
            self.a.load_slot(Reg::Rcx, sl_i);
            self.a.mov64_imm(Reg::R11, len as u64);
            self.a.alu_rr(0x39, Reg::Rcx, Reg::R11);
            self.a.jcc(0x8D, done);

            self.a.load_slot(Reg::Rdx, sl_ptr);
            self.a.mov_rm_idx8(Reg::Rax, Reg::Rdx, Reg::Rcx);

            if let Some(sl_exc) = exc_slot {
                let keep = self.a.new_label();
                self.a.load_slot(Reg::Rcx, sl_exc);
                self.a.alu_rr(0x39, Reg::Rax, Reg::Rcx);
                self.a.jcc(0x84, next_it);
                let sl_w = self.a.alloc_slot();
                self.a.store_slot(sl_w, Reg::Rax);
                self.a.call_c(jit_flat_eq as *const () as usize, &[CArg::Spill(sl_w), CArg::Spill(sl_exc)]);
                self.a.test_rr(Reg::Rax, Reg::Rax);
                self.a.jcc(0x8C, self.bail);
                self.a.jcc(0x85, next_it);
                self.a.bind(keep);
                self.a.load_slot(Reg::Rax, sl_w);
            }

            self.a.mov_mr(Reg::R14, (local as i32) * 8, Reg::Rax);
            body(self);

            self.a.bind(next_it);
            self.a.load_slot(Reg::Rcx, sl_i);
            self.a.alu_ri32(0, Reg::Rcx, 1);
            self.a.store_slot(sl_i, Reg::Rcx);
            self.a.jmp(lp);
            self.a.bind(done);
        }

        fn emit_all_subs(&mut self) {
            let mut idx = 0;
            while idx < self.subs.len() {
                let lbl = self.subs[idx].label;
                let tail_idx = self.subs[idx].tail_idx;
                let outer_tail = self.subs[idx].outer_tail;
                let items = self.subs[idx].items.clone();
                self.a.bind(lbl);
                self.a.alu_ri32(5, Reg::Rsp, 40);
                if !items[tail_idx..items.len() - 1].iter().any(Self::act_can_branch) && outer_tail.is_none() {
                    self.emit_seq_linear(&items, tail_idx, None);
                } else {
                    self.emit_seq_from(&items, tail_idx, outer_tail);
                }
                self.a.alu_ri32(0, Reg::Rsp, 40);
                self.a.ret();
                idx += 1;
            }
        }
    }

    unsafe extern "C" fn jit_word_list_ptr_only(ctx: *mut JitCtx, idx: u32) -> *const u64 {
        let assets = &*(*ctx).assets;
        assets.word_lists[idx as usize].as_ptr() as *const u64
    }

    fn compile_pred_code(prog: &FlatProg, assets: &mut JitAssets, expr: &FExpr) -> Option<Vec<u8>> {
        let a = Asm::new();
        let mut fc = FuncCompiler {
            prog,
            assets,
            a,
            bail: Label(0),
            subs: Vec::new(),
        };
        let bail = fc.a.new_label();
        fc.bail = bail;
        fc.a.emit_prologue();
        fc.emit_expr(expr);
        fc.a.check_tag(Reg::Rax, TAG_BOOL, bail);
        fc.a.alu_ri32(4, Reg::Rax, 1);
        fc.a.emit_epilogue();
        fc.a.bind(bail);
        fc.a.mov64_imm(Reg::Rax, (-1i64) as u64);
        fc.a.emit_epilogue();
        fc.a.finalize()
    }

    fn compile_next_code(prog: &FlatProg, assets: &mut JitAssets) -> Option<Vec<u8>> {
        let a = Asm::new();
        let mut fc = FuncCompiler {
            prog,
            assets,
            a,
            bail: Label(0),
            subs: Vec::new(),
        };
        let bail = fc.a.new_label();
        fc.bail = bail;
        fc.a.emit_prologue();
        fc.emit_act(&prog.next, None);
        fc.a.mov32_imm(Reg::Rax, 0);
        fc.a.emit_epilogue();
        fc.a.bind(bail);
        fc.a.mov64_imm(Reg::Rax, (-1i64) as u64);
        fc.a.emit_epilogue();
        fc.emit_all_subs();
        fc.a.finalize()
    }

    // ------------------------------------------------------------------------------------------ JitProg Public API

    pub struct JitProg {
        next_buf: ExecBuf,
        constraint_bufs: Vec<ExecBuf>,
        invariant_bufs: Vec<ExecBuf>,
        assets: Box<JitAssets>,
        total_words: usize,
        all_vars_mask: u64,
    }

    impl JitProg {
        pub fn compile(prog: &FlatProg) -> Option<Self> {
            let mut assets = Box::new(JitAssets::default());
            let next_code = compile_next_code(prog, &mut assets)?;
            let next_buf = ExecBuf::new(&next_code)?;

            let mut constraint_bufs = Vec::with_capacity(prog.constraints.len());
            for c in &prog.constraints {
                let code = compile_pred_code(prog, &mut assets, &c.expr)?;
                constraint_bufs.push(ExecBuf::new(&code)?);
            }

            let mut invariant_bufs = Vec::with_capacity(prog.invariants.len());
            for inv in &prog.invariants {
                let code = compile_pred_code(prog, &mut assets, &inv.expr)?;
                invariant_bufs.push(ExecBuf::new(&code)?);
            }

            Some(JitProg {
                next_buf,
                constraint_bufs,
                invariant_bufs,
                assets,
                total_words: prog.schema.total_words,
                all_vars_mask: prog.all_vars_mask,
            })
        }

        pub fn enum_next(
            &self,
            prog: &FlatProg,
            cur: &[FlatWord],
            out_words: &mut Vec<FlatWord>,
            out_dirty: &mut Vec<u64>,
        ) -> FR<usize> {
            let w = self.total_words;
            let mut next = [FlatWord::UNDEF; MAX_FLAT_WORDS];
            next[..w].copy_from_slice(cur);
            let mut locals = [FlatWord::UNDEF; MAX_LOCALS];
            let prev_words = out_words.len();
            let prev_dirty = out_dirty.len();
            let mut ctx = JitCtx {
                cur: cur.as_ptr() as *const u64,
                next: next.as_mut_ptr() as *mut u64,
                locals: locals.as_mut_ptr() as *mut u64,
                assigned: 0,
                dirty: 0,
                prog: prog as *const FlatProg,
                assets: &*self.assets as *const JitAssets,
                out_words: out_words as *mut Vec<FlatWord>,
                out_dirty: out_dirty as *mut Vec<u64>,
                nsucc: 0,
                width: w,
                all_vars_mask: self.all_vars_mask,
            };
            let f = self.next_buf.fn_at(0);
            let rc = unsafe { f(&mut ctx as *mut JitCtx) };
            if rc < 0 {
                out_words.truncate(prev_words);
                out_dirty.truncate(prev_dirty);
                return prog.enum_next(cur, out_words, out_dirty);
            }
            Ok(ctx.nsucc)
        }

        #[inline]
        pub fn check_conjs(
            &self,
            prog: &FlatProg,
            conjs: &[FlatConj],
            is_inv: bool,
            state: &[FlatWord],
            dirty_mask: u64,
        ) -> FR<bool> {
            if conjs.is_empty() {
                return Ok(true);
            }
            let bufs = if is_inv { &self.invariant_bufs } else { &self.constraint_bufs };
            let mut locals = [FlatWord::UNDEF; MAX_LOCALS];
            let mut ctx = JitCtx {
                cur: state.as_ptr() as *const u64,
                next: core::ptr::null_mut(),
                locals: locals.as_mut_ptr() as *mut u64,
                assigned: 0,
                dirty: 0,
                prog: prog as *const FlatProg,
                assets: &*self.assets as *const JitAssets,
                out_words: core::ptr::null_mut(),
                out_dirty: core::ptr::null_mut(),
                nsucc: 0,
                width: self.total_words,
                all_vars_mask: self.all_vars_mask,
            };
            for (i, c) in conjs.iter().enumerate() {
                if (c.var_mask & dirty_mask) == 0 {
                    continue;
                }
                let rc = unsafe { (bufs[i].fn_at(0))(&mut ctx as *mut JitCtx) };
                if rc < 0 {
                    let v = prog.eval_expr(&c.expr, state, &[], 0, &mut locals)?;
                    if v.tag() != TAG_BOOL {
                        return Err(FlatErr::Fallback);
                    }
                    if !v.as_bool() {
                        return Ok(false);
                    }
                } else if rc == 0 {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

#[cfg(target_arch = "x86_64")]
pub use x64::JitProg;

const _: fn() = || {
    fn assert_sync<T: Send + Sync>() {}
    assert_sync::<JitProg>();
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::flat::{BaseSet, DomSpec, ElemKind, FlatSchema, VarKind, VarLayout};

    fn mk_prog(vars: Vec<VarLayout>, bases: Vec<BaseSet>, doms: Vec<DomSpec>, next: FAct, invariants: Vec<FlatConj>) -> FlatProg {
        let total_words: usize = vars.iter().map(|v| v.width as usize).sum();
        let nvars = vars.len();
        let all_vars_mask = if nvars == 64 { u64::MAX } else { (1u64 << nvars) - 1 };
        FlatProg {
            schema: FlatSchema { vars: vars.into_boxed_slice(), bases, total_words, nvars },
            doms,
            next,
            constraints: Vec::new(),
            invariants,
            all_vars_mask,
            nlocals: 4,
        }
    }

    #[test]
    fn jit_matches_flat_choice_switch_exists_except_let() {
        let dom = DomSpec::IntRange { lo: 1, len: 3 };
        let bset_base = BaseSet {
            words: Box::new([FlatWord::pack_int(10), FlatWord::pack_int(20), FlatWord::pack_int(30)]),
        };
        let vars = vec![
            VarLayout { offset: 0, width: 1, kind: VarKind::Scalar },
            VarLayout { offset: 1, width: 3, kind: VarKind::Fcn1D { dom: dom.clone(), elem: ElemKind::Scalar } },
            VarLayout { offset: 4, width: 1, kind: VarKind::BitSet(0) },
        ];
        let next = FAct::Choice(Box::new([
            FAct::Switch {
                discr: FExpr::VarSlot { slot: 0, var: 0, primed: false },
                arms: Box::new([
                    (
                        FlatWord::pack_int(0),
                        FAct::Seq(Box::new([
                            FAct::AssignScalar {
                                var: 0,
                                offset: 0,
                                val: FExpr::Arith(
                                    ArithOp::Plus,
                                    Box::new(FExpr::VarSlot { slot: 0, var: 0, primed: false }),
                                    Box::new(FExpr::Const(FlatWord::pack_int(1))),
                                ),
                                expect_bset: None,
                            },
                            FAct::AssignExcept1 {
                                var: 1,
                                offset: 1,
                                dom_idx: 0,
                                idx: FExpr::Const(FlatWord::pack_int(2)),
                                val: FExpr::Arith(
                                    ArithOp::Plus,
                                    Box::new(FExpr::Local(0)),
                                    Box::new(FExpr::Const(FlatWord::pack_int(5))),
                                ),
                                at_local: Some(0),
                                expect_bset: None,
                            },
                            FAct::Unchanged(0b100),
                        ])),
                    ),
                    (
                        FlatWord::pack_int(1),
                        FAct::Seq(Box::new([
                            FAct::LetLocal {
                                local: 1,
                                val: FExpr::Const(FlatWord::pack_int(2)),
                                body: Box::new(FAct::Exists {
                                    local: 2,
                                    dom: FDom::BitSetExpr {
                                        expr: Box::new(FExpr::VarSlot { slot: 4, var: 2, primed: false }),
                                        base_id: 0,
                                    },
                                    body: Box::new(FAct::Seq(Box::new([
                                        FAct::Guard(FExpr::Arith(
                                            ArithOp::Gt,
                                            Box::new(FExpr::Local(2)),
                                            Box::new(FExpr::Const(FlatWord::pack_int(10))),
                                        )),
                                        FAct::AssignScalar {
                                            var: 0,
                                            offset: 0,
                                            val: FExpr::Local(2),
                                            expect_bset: None,
                                        },
                                        FAct::Unchanged(0b010),
                                        FAct::AssignScalar {
                                            var: 2,
                                            offset: 4,
                                            val: FExpr::BitSetDiff(
                                                Box::new(FExpr::VarSlot { slot: 4, var: 2, primed: false }),
                                                Box::new(FExpr::BitSetSingleton(Box::new(FExpr::Local(2)), 0)),
                                                0,
                                            ),
                                            expect_bset: Some(0),
                                        },
                                    ]))),
                                }),
                            },
                        ])),
                    ),
                ]),
            },
            FAct::Seq(Box::new([
                FAct::Guard(FExpr::Arith(
                    ArithOp::Lt,
                    Box::new(FExpr::VarSlot { slot: 0, var: 0, primed: false }),
                    Box::new(FExpr::Const(FlatWord::pack_int(2))),
                )),
                FAct::Unchanged(0b111),
            ])),
        ]));
        let invariants = vec![
            FlatConj {
                expr: FExpr::Arith(
                    ArithOp::Ge,
                    Box::new(FExpr::BitSetCard(Box::new(FExpr::VarSlot { slot: 4, var: 2, primed: false }))),
                    Box::new(FExpr::Const(FlatWord::pack_int(1))),
                ),
                var_mask: 0b100,
            },
            FlatConj {
                expr: FExpr::AllInRange { offset: 1, len: 3, pred: RangePred::IntRange(0, 100) },
                var_mask: 0b010,
            },
        ];
        let prog = mk_prog(vars, vec![bset_base], vec![dom], next, invariants);
        let jit = JitProg::compile(&prog).expect("JIT compile on x86_64");

        for x0 in [0, 1] {
            let cur = [
                FlatWord::pack_int(x0),
                FlatWord::pack_int(1),
                FlatWord::pack_int(2),
                FlatWord::pack_int(3),
                FlatWord::pack_bset(0, 0b111),
            ];
            let mut fw = Vec::new();
            let mut fd = Vec::new();
            let fn_cnt = prog.enum_next(&cur, &mut fw, &mut fd).unwrap();

            let mut jw = Vec::new();
            let mut jd = Vec::new();
            let j_cnt = jit.enum_next(&prog, &cur, &mut jw, &mut jd).unwrap();

            assert_eq!(fn_cnt, j_cnt);
            assert_eq!(fw, jw);
            assert_eq!(fd, jd);

            for s in jw.chunks_exact(5) {
                let f_inv = prog.check_conjs(&prog.invariants, s, u64::MAX).unwrap();
                let j_inv = jit.check_conjs(&prog, &prog.invariants, true, s, u64::MAX).unwrap();
                assert_eq!(f_inv, j_inv);
            }
        }
    }

    #[test]
    fn jit_overflow_and_bounds_fallback() {
        let dom = DomSpec::IntRange { lo: 1, len: 2 };
        let vars = vec![
            VarLayout { offset: 0, width: 1, kind: VarKind::Scalar },
            VarLayout { offset: 1, width: 2, kind: VarKind::Fcn1D { dom: dom.clone(), elem: ElemKind::Scalar } },
        ];
        let next = FAct::Seq(Box::new([
            FAct::AssignScalar {
                var: 0,
                offset: 0,
                val: FExpr::Arith(
                    ArithOp::Plus,
                    Box::new(FExpr::Const(FlatWord::pack_int(i32::MAX))),
                    Box::new(FExpr::VarSlot { slot: 0, var: 0, primed: false }),
                ),
                expect_bset: None,
            },
            FAct::AssignExcept1 {
                var: 1,
                offset: 1,
                dom_idx: 0,
                idx: FExpr::VarSlot { slot: 1, var: 1, primed: false },
                val: FExpr::Const(FlatWord::pack_int(9)),
                at_local: None,
                expect_bset: None,
            },
        ]));
        let prog = mk_prog(vars, Vec::new(), vec![dom], next, Vec::new());
        let jit = JitProg::compile(&prog).expect("JIT compile");

        let cur_ovf = [FlatWord::pack_int(1), FlatWord::pack_int(1), FlatWord::pack_int(2)];
        let mut w = Vec::new();
        let mut d = Vec::new();
        // `FlatProg::enum_next` also returns Fallback on i32::MAX + 1, verifying safe bailout without corrupting `w`
        assert!(matches!(jit.enum_next(&prog, &cur_ovf, &mut w, &mut d), Err(FlatErr::Fallback)));
        assert!(w.is_empty());

        let cur_oob = [FlatWord::pack_int(0), FlatWord::pack_int(99), FlatWord::pack_int(2)];
        assert!(matches!(jit.enum_next(&prog, &cur_oob, &mut w, &mut d), Err(FlatErr::Fallback)));
        assert!(w.is_empty());

        let cur_ok = [FlatWord::pack_int(0), FlatWord::pack_int(2), FlatWord::pack_int(1)];
        assert_eq!(jit.enum_next(&prog, &cur_ok, &mut w, &mut d).unwrap(), 1);
        assert_eq!(w, vec![FlatWord::pack_int(i32::MAX), FlatWord::pack_int(2), FlatWord::pack_int(9)]);
    }
}
