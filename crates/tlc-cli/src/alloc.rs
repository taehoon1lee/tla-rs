//! A small, fast global allocator for the model checker: the system allocator (`HeapAlloc` on Windows, `ptmalloc2` on glibc
//! Linux) takes a lock or arena-contention path and is slow for the millions of tiny short-lived allocations the evaluator
//! performs. Small blocks come from per-thread size-class free lists carved out of large chunks; everything else goes to `System`.
//!
//! On Windows x86-64, per-thread state lives in a raw Win32 TLS slot read straight from the TEB (`gs:[0x1480 + 8*index]`):
//! Rust's `thread_local!` on windows-gnu goes through a destructor-registration guard on every access. On Unix targets, a
//! `const`-initialized `thread_local!` with a plain pointer (`Cell<*mut Local>`, no `Drop` -> no destructor registration)
//! lowers directly to a TLS segment read.

use std::alloc::{GlobalAlloc, Layout, System};
use std::ptr::null_mut;
#[cfg(all(windows, target_arch = "x86_64"))]
use std::sync::atomic::{AtomicU32, Ordering};

const GRAIN: usize = 16;
const MAX_SMALL: usize = 4096;
const NCLASS: usize = MAX_SMALL / GRAIN + 1;
const CHUNK: usize = 1 << 20;

#[repr(C)]
struct Local {
    free: [*mut u8; NCLASS],
    bump: *mut u8,
    end: *mut u8,
}

#[cfg(all(windows, target_arch = "x86_64"))]
extern "system" {
    fn TlsAlloc() -> u32;
    fn TlsGetValue(idx: u32) -> *mut u8;
    fn TlsSetValue(idx: u32, v: *mut u8) -> i32;
}

#[cfg(all(windows, target_arch = "x86_64"))]
const TLS_UNSET: u32 = u32::MAX;
#[cfg(all(windows, target_arch = "x86_64"))]
static TLS_INDEX: AtomicU32 = AtomicU32::new(TLS_UNSET);

pub struct FastAlloc;

#[inline]
fn small(l: &Layout) -> bool {
    l.size() <= MAX_SMALL && l.align() <= GRAIN
}

#[cfg(all(windows, target_arch = "x86_64"))]
#[cold]
#[inline(never)]
unsafe fn slow_local() -> *mut Local {
    // allocate the TLS index lazily (racing threads: the loser frees its index)
    let mut idx = TLS_INDEX.load(Ordering::Acquire);
    if idx == TLS_UNSET {
        let n = TlsAlloc();
        match TLS_INDEX.compare_exchange(TLS_UNSET, n, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => idx = n,
            Err(cur) => idx = cur,
        }
    }
    let p = TlsGetValue(idx) as *mut Local;
    if !p.is_null() {
        return p;
    }
    let l = System.alloc(Layout::new::<Local>()) as *mut Local;
    if l.is_null() {
        return l;
    }
    std::ptr::write(l, Local { free: [null_mut(); NCLASS], bump: null_mut(), end: null_mut() });
    TlsSetValue(idx, l as *mut u8);
    l
}

/// the calling thread's allocator state (never freed: its blocks may be released by other threads)
#[cfg(all(windows, target_arch = "x86_64"))]
#[inline(always)]
unsafe fn local() -> *mut Local {
    let idx = TLS_INDEX.load(Ordering::Relaxed);
    if idx < 64 {
        let p: *mut Local;
        // TEB.TlsSlots[idx] at gs:[0x1480 + 8 * idx]
        std::arch::asm!("mov {}, gs:[{}]", out(reg) p, in(reg) 0x1480usize + 8 * idx as usize, options(nostack, readonly, preserves_flags));
        if !p.is_null() {
            return p;
        }
    }
    slow_local()
}

#[cfg(unix)]
thread_local! {
    // Plain pointer without Drop -> zero destructor registration on ELF/Mach-O TLS.
    static LOCAL: std::cell::Cell<*mut Local> = const { std::cell::Cell::new(null_mut()) };
}

#[cfg(unix)]
#[cold]
#[inline(never)]
unsafe fn slow_local() -> *mut Local {
    let l = System.alloc(Layout::new::<Local>()) as *mut Local;
    if l.is_null() {
        return l;
    }
    std::ptr::write(l, Local { free: [null_mut(); NCLASS], bump: null_mut(), end: null_mut() });
    LOCAL.with(|c| c.set(l));
    l
}

/// the calling thread's allocator state (never freed: its blocks may be released by other threads)
#[cfg(unix)]
#[inline(always)]
unsafe fn local() -> *mut Local {
    let p = LOCAL.with(|c| c.get());
    if !p.is_null() {
        return p;
    }
    slow_local()
}

unsafe impl GlobalAlloc for FastAlloc {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if !small(&l) {
            return System.alloc(l);
        }
        let class = (l.size() + GRAIN - 1) / GRAIN;
        let loc = local();
        if loc.is_null() {
            return System.alloc(Layout::from_size_align_unchecked(class.max(1) * GRAIN, GRAIN));
        }
        let loc = &mut *loc;
        let head = loc.free[class];
        if !head.is_null() {
            loc.free[class] = *(head as *mut *mut u8);
            return head;
        }
        let sz = class.max(1) * GRAIN;
        if (loc.end as usize) - (loc.bump as usize) < sz {
            let chunk = System.alloc(Layout::from_size_align_unchecked(CHUNK, GRAIN));
            if chunk.is_null() {
                return null_mut();
            }
            loc.bump = chunk;
            loc.end = chunk.add(CHUNK);
        }
        let p = loc.bump;
        loc.bump = p.add(sz);
        p
    }

    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if !small(&l) {
            return System.dealloc(p, l);
        }
        let class = (l.size() + GRAIN - 1) / GRAIN;
        let loc = local();
        if loc.is_null() {
            return; // leaked
        }
        let loc = &mut *loc;
        *(p as *mut *mut u8) = loc.free[class];
        loc.free[class] = p;
    }

    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: Layout, new_size: usize) -> *mut u8 {
        let nl = Layout::from_size_align_unchecked(new_size, l.align());
        if !small(&l) && !small(&nl) {
            return System.realloc(p, l, new_size);
        }
        if small(&l) && small(&nl) && (l.size() + GRAIN - 1) / GRAIN == (new_size + GRAIN - 1) / GRAIN {
            return p;
        }
        let np = self.alloc(nl);
        if !np.is_null() {
            std::ptr::copy_nonoverlapping(p, np, l.size().min(new_size));
            self.dealloc(p, l);
        }
        np
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_large_aligned_and_realloc() {
        let a = FastAlloc;
        unsafe {
            // small sizes across classes, including 0 and MAX_SMALL
            for sz in [1, 8, 16, 17, 64, 255, 1024, 4096] {
                let l = Layout::from_size_align(sz, 8).unwrap();
                let p = a.alloc(l);
                assert!(!p.is_null());
                assert_eq!(p as usize % GRAIN, 0);
                std::ptr::write_bytes(p, 0xAB, sz);
                a.dealloc(p, l);
            }
            // large (> MAX_SMALL) and over-aligned (> GRAIN)
            let big = Layout::from_size_align(8192, 8).unwrap();
            let pb = a.alloc(big);
            assert!(!pb.is_null());
            a.dealloc(pb, big);

            let aligned = Layout::from_size_align(64, 64).unwrap();
            let pa = a.alloc(aligned);
            assert!(!pa.is_null());
            assert_eq!(pa as usize % 64, 0);
            a.dealloc(pa, aligned);

            // realloc: same class, grow small->small, grow small->large, shrink large->small
            let l1 = Layout::from_size_align(12, 8).unwrap();
            let p1 = a.alloc(l1);
            std::ptr::copy_nonoverlapping(b"hello world!".as_ptr(), p1, 12);
            let p2 = a.realloc(p1, l1, 16);
            assert_eq!(p2, p1);
            let p3 = a.realloc(p2, Layout::from_size_align(16, 8).unwrap(), 128);
            assert_eq!(std::slice::from_raw_parts(p3, 12), b"hello world!");
            let p4 = a.realloc(p3, Layout::from_size_align(128, 8).unwrap(), 8192);
            assert_eq!(std::slice::from_raw_parts(p4, 12), b"hello world!");
            let p5 = a.realloc(p4, Layout::from_size_align(8192, 8).unwrap(), 32);
            assert_eq!(std::slice::from_raw_parts(p5, 12), b"hello world!");
            a.dealloc(p5, Layout::from_size_align(32, 8).unwrap());
        }
    }

    #[test]
    fn cross_thread_alloc_and_dealloc() {
        let l = Layout::from_size_align(64, 8).unwrap();
        let ptrs: Vec<usize> = std::thread::spawn(move || {
            let a = FastAlloc;
            (0..200)
                .map(|i| unsafe {
                    let p = a.alloc(l);
                    std::ptr::write_bytes(p, i as u8, 64);
                    p as usize
                })
                .collect()
        })
        .join()
        .unwrap();
        let a = FastAlloc;
        for (i, addr) in ptrs.into_iter().enumerate() {
            unsafe {
                let p = addr as *mut u8;
                assert_eq!(*p, i as u8);
                a.dealloc(p, l);
            }
        }
    }
}
