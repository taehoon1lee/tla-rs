//! A compact byte encoding of state values that can cross threads.
//!
//! Not a port of a Java file.  The evaluator's values are `Rc`-based and stay inside the thread that built them; the parallel
//! search (`tlc-check/src/par.rs`) hands states from one worker thread to another as bytes.  `decode_state(encode_state(v))` has
//! the same structure as `v` (same variants, same element order), so it compares, hashes and fingerprints like `v`.
//! Lazily evaluated values (`SetPred`, `FcnLam`, `SUBSET S` of a small `S`, ...) are brought into normal form first
//! (`Value::normalize`), the same transformation a value goes through when it is stored in a state; a value that cannot be
//! brought into a concrete form makes `encode_state` return `false` (the caller then does not use the parallel search).

use crate::value::*;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::RwLock;

const T_FALSE: u8 = 0;
const T_TRUE: u8 = 1;
const T_INT: u8 = 2;
const T_STR: u8 = 3;
const T_MODEL: u8 = 4;
const T_SET: u8 = 5;
const T_TUPLE: u8 = 6;
const T_FCN: u8 = 7;
const T_INTERVAL: u8 = 8;
const T_SETU: u8 = 9;
const T_SUBSET: u8 = 10;
const T_SEQOF: u8 = 11;
const T_NAT: u8 = 12;
const T_INT_SET: u8 = 13;
const T_REAL: u8 = 14;
const T_STRING: u8 = 15;
const T_NEG1: u8 = 16;
const T_FCN_DOM: u8 = 17;
/// tags 32..=47 encode integers 0..=15 in 1 byte
const T_INT0: u8 = 32;

/// Thread-safe shared pool of interned function domains (canonical encoded bytes -> ID).
#[derive(Default)]
pub struct DomPool {
    inner: RwLock<(HashMap<Vec<u8>, u32>, Vec<Vec<u8>>)>,
}

impl DomPool {
    pub fn new() -> Self {
        Self::default()
    }

    fn intern_bytes(&self, bytes: &[u8]) -> Option<u32> {
        {
            let r = self.inner.read().unwrap();
            if let Some(&id) = r.0.get(bytes) {
                return Some(id);
            }
        }
        let mut w = self.inner.write().unwrap();
        if let Some(&id) = w.0.get(bytes) {
            return Some(id);
        }
        let id = u32::try_from(w.1.len()).ok()?;
        let owned = bytes.to_vec();
        w.1.push(owned.clone());
        w.0.insert(owned, id);
        Some(id)
    }
}

/// Per-thread cache avoiding lock contention and domain re-encoding/decoding across states.
#[derive(Default)]
pub struct WorkerDoms {
    enc_cache: HashMap<usize, (u32, Rc<Vec<Value>>)>,
    dec_cache: Vec<Option<Rc<Vec<Value>>>>,
    scratch: Vec<u8>,
}

impl WorkerDoms {
    pub fn new() -> Self {
        Self::default()
    }

    fn intern_dom(&mut self, pool: &DomPool, dom: &Rc<Vec<Value>>) -> Option<u32> {
        let ptr = Rc::as_ptr(dom) as usize;
        if let Some((id, _)) = self.enc_cache.get(&ptr) {
            return Some(*id);
        }
        self.scratch.clear();
        put_u(&mut self.scratch, dom.len() as u64);
        for e in dom.iter() {
            if !encode_inner(e, &mut self.scratch, None) {
                return None;
            }
        }
        let id = pool.intern_bytes(&self.scratch)?;
        if self.enc_cache.len() < 4096 {
            self.enc_cache.insert(ptr, (id, dom.clone()));
        }
        Some(id)
    }

    fn decode_dom(&mut self, pool: &DomPool, id: usize) -> Option<Rc<Vec<Value>>> {
        if let Some(Some(dom)) = self.dec_cache.get(id) {
            return Some(dom.clone());
        }
        let bytes = {
            let r = pool.inner.read().unwrap();
            r.1.get(id)?.clone()
        };
        let mut p = 0usize;
        let n = get_u(&bytes, &mut p)? as usize;
        let mut dom = Vec::with_capacity(n);
        for _ in 0..n {
            dom.push(decode_inner(&bytes, &mut p, None)?);
        }
        if p != bytes.len() {
            return None;
        }
        let rc = Rc::new(dom);
        if id < 65_536 {
            if self.dec_cache.len() <= id {
                self.dec_cache.resize(id + 1, None);
            }
            self.dec_cache[id] = Some(rc.clone());
        }
        Some(rc)
    }
}

#[inline]
fn put_u(out: &mut Vec<u8>, mut x: u64) {
    while x >= 0x80 {
        out.push((x as u8) | 0x80);
        x >>= 7;
    }
    out.push(x as u8);
}

#[inline]
fn put_i(out: &mut Vec<u8>, x: i64) {
    put_u(out, ((x << 1) ^ (x >> 63)) as u64);
}

#[inline]
fn get_u(b: &[u8], p: &mut usize) -> Option<u64> {
    let mut x = 0u64;
    let mut shift = 0;
    loop {
        let byte = *b.get(*p)?;
        *p += 1;
        x |= ((byte & 0x7F) as u64) << shift;
        if byte < 0x80 {
            return Some(x);
        }
        shift += 7;
        if shift > 63 {
            return None;
        }
    }
}

#[inline]
fn get_i(b: &[u8], p: &mut usize) -> Option<i64> {
    let u = get_u(b, p)?;
    Some(((u >> 1) as i64) ^ -((u & 1) as i64))
}

/// can `encode` write this value as it is (without normalizing it first)?
fn concrete(v: &Value) -> bool {
    matches!(
        v,
        Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Model(_)
            | Value::Set(_)
            | Value::Tuple(_)
            | Value::Fcn(_)
            | Value::Interval(..)
            | Value::SetU(_)
            | Value::Subset(_)
            | Value::SeqOf(_)
            | Value::NatSet
            | Value::IntSet
            | Value::RealSet
            | Value::StringSet
    )
}

fn encode_inner(v: &Value, out: &mut Vec<u8>, mut ctx: Option<(&DomPool, &mut WorkerDoms)>) -> bool {
    match v {
        Value::Bool(b) => out.push(if *b { T_TRUE } else { T_FALSE }),
        Value::Int(i) if (0..=15).contains(i) => out.push(T_INT0 + (*i as u8)),
        Value::Int(-1) => out.push(T_NEG1),
        Value::Int(i) => {
            out.push(T_INT);
            put_i(out, *i as i64);
        }
        Value::Str(id) => {
            out.push(T_STR);
            put_u(out, *id as u64);
        }
        Value::Model(id) => {
            out.push(T_MODEL);
            put_u(out, *id as u64);
        }
        Value::Set(s) | Value::SetU(s) => {
            out.push(match v {
                Value::Set(_) => T_SET,
                _ => T_SETU,
            });
            put_u(out, s.len() as u64);
            for e in s.iter() {
                if !encode_inner(e, out, ctx.as_mut().map(|(p, w)| (*p, &mut **w))) {
                    return false;
                }
            }
        }
        Value::Tuple(s) => {
            out.push(T_TUPLE);
            put_u(out, s.len() as u64);
            for e in s.iter() {
                if !encode_inner(e, out, ctx.as_mut().map(|(p, w)| (*p, &mut **w))) {
                    return false;
                }
            }
        }
        Value::Fcn(f) => {
            if let Some((pool, w)) = ctx.as_mut() {
                if let Some(id) = w.intern_dom(pool, &f.dom) {
                    out.push(T_FCN_DOM);
                    put_u(out, id as u64);
                    for e in f.vals.iter() {
                        if !encode_inner(e, out, Some((*pool, &mut **w))) {
                            return false;
                        }
                    }
                    return true;
                }
            }
            out.push(T_FCN);
            put_u(out, f.dom.len() as u64);
            for e in f.dom.iter() {
                if !encode_inner(e, out, None) {
                    return false;
                }
            }
            for e in f.vals.iter() {
                if !encode_inner(e, out, ctx.as_mut().map(|(p, w)| (*p, &mut **w))) {
                    return false;
                }
            }
        }
        Value::Interval(lo, hi) => {
            out.push(T_INTERVAL);
            put_i(out, *lo as i64);
            put_i(out, *hi as i64);
        }
        Value::Subset(b) => {
            out.push(T_SUBSET);
            return encode_inner(b, out, ctx);
        }
        Value::SeqOf(b) => {
            out.push(T_SEQOF);
            return encode_inner(b, out, ctx);
        }
        Value::NatSet => out.push(T_NAT),
        Value::IntSet => out.push(T_INT_SET),
        Value::RealSet => out.push(T_REAL),
        Value::StringSet => out.push(T_STRING),
        _ => match v.normalize() {
            Ok(n) if concrete(&n) => return encode_inner(&n, out, ctx),
            _ => return false,
        },
    }
    true
}

/// Append the encoding of a state; `false` (and `out` unchanged) if a value cannot be encoded.
pub fn encode_state(vals: &[Value], out: &mut Vec<u8>) -> bool {
    let mark = out.len();
    for v in vals {
        if !encode_inner(v, out, None) {
            out.truncate(mark);
            return false;
        }
    }
    true
}

/// Append the encoding of a state using shared function-domain interning.
pub fn encode_state_pooled(pool: &DomPool, w: &mut WorkerDoms, vals: &[Value], out: &mut Vec<u8>) -> bool {
    let mark = out.len();
    for v in vals {
        if !encode_inner(v, out, Some((pool, w))) {
            out.truncate(mark);
            return false;
        }
    }
    true
}

fn decode_inner(b: &[u8], p: &mut usize, mut ctx: Option<(&DomPool, &mut WorkerDoms)>) -> Option<Value> {
    let tag = *b.get(*p)?;
    *p += 1;
    Some(match tag {
        T_FALSE => Value::Bool(false),
        T_TRUE => Value::Bool(true),
        t if (T_INT0..T_INT0 + 16).contains(&t) => Value::Int((t - T_INT0) as i32),
        T_NEG1 => Value::Int(-1),
        T_INT => Value::Int(get_i(b, p)? as i32),
        T_STR => Value::Str(get_u(b, p)? as u32),
        T_MODEL => Value::Model(get_u(b, p)? as u32),
        T_SET | T_TUPLE | T_SETU => {
            let n = get_u(b, p)? as usize;
            let mut v = Vec::with_capacity(n);
            for _ in 0..n {
                v.push(decode_inner(b, p, ctx.as_mut().map(|(pl, w)| (*pl, &mut **w)))?);
            }
            match tag {
                T_SET => Value::Set(Rc::new(v)),
                T_TUPLE => Value::tuple(v),
                _ => Value::SetU(Rc::new(v)),
            }
        }
        T_FCN => {
            let n = get_u(b, p)? as usize;
            let mut dom = Vec::with_capacity(n);
            for _ in 0..n {
                dom.push(decode_inner(b, p, None)?);
            }
            let mut vals = Vec::with_capacity(n);
            for _ in 0..n {
                vals.push(decode_inner(b, p, ctx.as_mut().map(|(pl, w)| (*pl, &mut **w)))?);
            }
            Value::Fcn(Rc::new(Fcn::new(Rc::new(dom), vals)))
        }
        T_FCN_DOM => {
            let id = get_u(b, p)? as usize;
            let Some((pool, w)) = ctx.as_mut() else {
                return None;
            };
            let dom = w.decode_dom(pool, id)?;
            let n = dom.len();
            let mut vals = Vec::with_capacity(n);
            for _ in 0..n {
                vals.push(decode_inner(b, p, Some((*pool, &mut **w)))?);
            }
            Value::Fcn(Rc::new(Fcn::new(dom, vals)))
        }
        T_INTERVAL => {
            let lo = get_i(b, p)? as i32;
            let hi = get_i(b, p)? as i32;
            Value::Interval(lo, hi)
        }
        T_SUBSET => Value::Subset(Rc::new(decode_inner(b, p, ctx)?)),
        T_SEQOF => Value::SeqOf(Rc::new(decode_inner(b, p, ctx)?)),
        T_NAT => Value::NatSet,
        T_INT_SET => Value::IntSet,
        T_REAL => Value::RealSet,
        T_STRING => Value::StringSet,
        _ => return None,
    })
}

/// Decode a state into `out`, reusing its capacity; `false` for malformed input.
pub fn decode_state_into(buf: &[u8], nvars: usize, out: &mut Vec<Value>) -> bool {
    out.clear();
    if out.capacity() < nvars {
        out.reserve(nvars - out.capacity());
    }
    let mut p = 0;
    for _ in 0..nvars {
        let Some(v) = decode_inner(buf, &mut p, None) else {
            return false;
        };
        out.push(v);
    }
    p == buf.len()
}

/// Decode a state into `out` using shared function-domain interning.
pub fn decode_state_pooled(pool: &DomPool, w: &mut WorkerDoms, buf: &[u8], nvars: usize, out: &mut Vec<Value>) -> bool {
    out.clear();
    if out.capacity() < nvars {
        out.reserve(nvars - out.capacity());
    }
    let mut p = 0;
    for _ in 0..nvars {
        let Some(v) = decode_inner(buf, &mut p, Some((pool, w))) else {
            return false;
        };
        out.push(v);
    }
    p == buf.len()
}

/// The state encoded in `buf` (exactly `nvars` values); `None` for malformed input.
pub fn decode_state(buf: &[u8], nvars: usize) -> Option<Vec<Value>> {
    let mut vals = Vec::with_capacity(nvars);
    decode_state_into(buf, nvars, &mut vals).then_some(vals)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rt(v: Value) -> Value {
        let mut b = vec![];
        assert!(encode_state(std::slice::from_ref(&v), &mut b));
        let mut d = decode_state(&b, 1).unwrap();
        d.pop().unwrap()
    }

    #[test]
    fn scalars_and_collections_round_trip() {
        let s = Value::set_from(vec![Value::Int(3), Value::Int(-1), Value::Int(7)]).unwrap();
        let t = Value::tuple(vec![Value::Bool(true), Value::str("x"), s.clone()]);
        let r = Value::record(vec![(tla_sany::intern::intern("a"), Value::Int(1)), (tla_sany::intern::intern("b"), t.clone())]);
        for v in [Value::Int(i32::MIN), Value::Int(i32::MAX), Value::Bool(false), s, t, r, Value::Interval(2, 9), Value::NatSet] {
            let d = rt(v.clone());
            assert_eq!(v.to_tla(), d.to_tla());
            assert!(v.eq_val(&d).unwrap_or(true));
            let (mut h1, mut h2) = (Hasher::new(), Hasher::new());
            if v.hash_into(&mut h1).is_ok() {
                d.hash_into(&mut h2).unwrap();
                assert_eq!(h1.finish(), h2.finish());
            }
        }
    }

    #[test]
    fn malformed_input_is_rejected() {
        assert!(decode_state(&[T_SET, 5, T_INT], 1).is_none());
        assert!(decode_state(&[99], 1).is_none());
        assert!(decode_state(&[T_TRUE, T_TRUE], 1).is_none());
    }

    #[test]
    fn small_ints_and_pooled_fcn_round_trip() {
        let pool = DomPool::new();
        let mut w1 = WorkerDoms::new();
        let mut w2 = WorkerDoms::new();
        let r1 = Value::record(vec![
            (tla_sany::intern::intern("x"), Value::Int(0)),
            (tla_sany::intern::intern("y"), Value::Int(15)),
            (tla_sany::intern::intern("z"), Value::Int(-1)),
        ]);
        let r2 = Value::record(vec![
            (tla_sany::intern::intern("x"), Value::Int(16)),
            (tla_sany::intern::intern("y"), Value::Int(-2)),
            (tla_sany::intern::intern("z"), Value::Int(5)),
        ]);
        let mut b1 = Vec::new();
        let mut b2 = Vec::new();
        assert!(encode_state_pooled(&pool, &mut w1, std::slice::from_ref(&r1), &mut b1));
        assert!(encode_state_pooled(&pool, &mut w1, std::slice::from_ref(&r2), &mut b2));
        // small ints 0..=15 and -1 take 1 byte each; pooled domain saves bytes vs plain encode_state
        let mut plain = Vec::new();
        assert!(encode_state(std::slice::from_ref(&r1), &mut plain));
        assert!(b1.len() < plain.len());

        let mut out1 = Vec::new();
        let mut out2 = Vec::new();
        assert!(decode_state_pooled(&pool, &mut w2, &b1, 1, &mut out1));
        assert!(decode_state_pooled(&pool, &mut w2, &b2, 1, &mut out2));
        assert!(out1[0].eq_val(&r1).unwrap());
        assert!(out2[0].eq_val(&r2).unwrap());
        if let (Value::Fcn(f1), Value::Fcn(f2)) = (&out1[0], &out2[0]) {
            assert!(Rc::ptr_eq(&f1.dom, &f2.dom));
        } else {
            unreachable!();
        }
    }
}
