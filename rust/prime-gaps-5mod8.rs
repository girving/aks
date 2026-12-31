#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
---
//! Gaps between consecutive primes `≡ 5 (mod 8)`, for choosing the Cramér-type hypothesis
//! `SmallGaps` in `AKS/Uniform/NextPrime.lean`.
//!
//! For consecutive primes `p < p'` both `≡ 5 (mod 8)`, the gap `g = p' - p` bounds
//! `nextPrime n - n` for every `n ∈ [p, p')`, worst at `n = p`. Prints the record (maximal) gaps
//! with `g / ln² p`, `g / log₂² p`, `g / size(p)²`, and the maxima of the ratios over `p ≥ 7362`
//! (measured from `n = max(p, 7362)`).
//!
//! Usage: `cargo +nightly -Zscript rust/prime-gaps-5mod8.rs [N] [threads]` (default `N = 10^11`, 16 threads).

use std::thread;

fn small_primes(lim: u64) -> Vec<u64> {
    let lim = lim as usize;
    let mut is = vec![true; lim + 1];
    is[0] = false;
    if lim >= 1 { is[1] = false; }
    let mut i = 2;
    while i * i <= lim {
        if is[i] { let mut j = i * i; while j <= lim { is[j] = false; j += i; } }
        i += 1;
    }
    (0..=lim).filter(|&k| is[k]).map(|k| k as u64).collect()
}

fn size(x: u64) -> u32 { 64 - x.leading_zeros() }

#[derive(Default, Clone)]
struct Chunk {
    first: Option<u64>,
    last: Option<u64>,
    gaps: Vec<(u64, u64)>, // (p, g) local records within the chunk
    max_size: (f64, u64, u64), // max g / size(n)^2 over n = max(p, 7362) with p' > 7362
    max_ln: (f64, u64, u64),
}

const START: u64 = 7362;

fn note(c: &mut Chunk, p: u64, q: u64) {
    let g = q - p;
    if c.gaps.last().map_or(true, |&(_, h)| g > h) { c.gaps.push((p, g)); }
    if q > START {
        let n = p.max(START);
        let gn = (q - n) as f64;
        let rs = gn / (size(n) as f64).powi(2);
        if rs > c.max_size.0 { c.max_size = (rs, n, q); }
        let rl = gn / (n as f64).ln().powi(2);
        if rl > c.max_ln.0 { c.max_ln = (rl, n, q); }
    }
}

/// Sieve `[lo, hi)` (lo odd) in segments, collecting primes `≡ 5 mod 8`.
fn run(lo: u64, hi: u64, ps: &[u64]) -> Chunk {
    const SEG: u64 = 1 << 21; // odd numbers per segment
    let mut c = Chunk::default();
    let mut seg = vec![0u8; SEG as usize];
    let mut prev: Option<u64> = None;
    let mut a = lo | 1;
    while a < hi {
        let b = (a + 2 * SEG).min(hi);
        let len = ((b - a + 1) / 2) as usize;
        seg[..len].fill(1);
        for &p in &ps[1..] {
            if p * p >= b { break; }
            let mut s = p * p;
            if s < a { s = (a + p - 1) / p * p; if s % 2 == 0 { s += p; } }
            let mut k = ((s - a) / 2) as usize;
            while k < len { seg[k] = 0; k += p as usize; }
        }
        for k in 0..len {
            if seg[k] != 0 {
                let x = a + 2 * k as u64;
                if x % 8 == 5 && x > 1 {
                    if c.first.is_none() { c.first = Some(x); }
                    if let Some(p) = prev { note(&mut c, p, x); }
                    prev = Some(x);
                }
            }
        }
        a = b + (b % 2 == 0) as u64;
        if a % 2 == 0 { a += 1; }
    }
    c.last = prev;
    c
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: u64 = args.get(1).map_or(100_000_000_000, |s| s.parse().unwrap());
    let t: u64 = args.get(2).map_or(16, |s| s.parse().unwrap());
    let ps = small_primes((n as f64).sqrt() as u64 + 2);
    let step = (n / t / 2 + 1) * 2;
    let chunks: Vec<Chunk> = thread::scope(|sc| {
        let hs: Vec<_> = (0..t).map(|i| {
            let ps = &ps;
            let (lo, hi) = ((i * step).max(3), ((i + 1) * step).min(n));
            sc.spawn(move || if lo < hi { run(lo, hi, ps) } else { Chunk::default() })
        }).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    // Stitch: global records and maxima.
    let mut all = Chunk::default();
    let mut prev: Option<u64> = None;
    for c in &chunks {
        if let (Some(p), Some(q)) = (prev, c.first) { note(&mut all, p, q); }
        for &(p, g) in &c.gaps {
            if all.gaps.last().map_or(true, |&(_, h)| g > h) { all.gaps.push((p, g)); }
        }
        if c.max_size.0 > all.max_size.0 { all.max_size = c.max_size; }
        if c.max_ln.0 > all.max_ln.0 { all.max_ln = c.max_ln; }
        if c.last.is_some() { prev = c.last; }
    }
    println!("record gaps between consecutive primes = 5 mod 8, up to {n}");
    println!("{:>14} {:>6} {:>9} {:>10} {:>10} {:>5}", "p", "g", "g/ln²p", "g/log₂²p", "g/size²", "size");
    for &(p, g) in &all.gaps {
        let l = (p as f64).ln();
        let l2 = (p as f64).log2();
        let s = size(p) as f64;
        println!("{p:>14} {g:>6} {:>9.4} {:>10.4} {:>10.4} {:>5}", g as f64 / (l * l),
            g as f64 / (l2 * l2), g as f64 / (s * s), size(p));
    }
    let (r, a, b) = all.max_size;
    println!("max over n >= {START} of (nextPrime n - n) / size(n)²: {r:.4} at n = {a}, next = {b}");
    let (r, a, b) = all.max_ln;
    println!("max over n >= {START} of (nextPrime n - n) / ln² n:   {r:.4} at n = {a}, next = {b}");
    println!("Cramér scale for one class mod 8: φ(8) = 4 times ln² p; Granville: ≈ 4·2e^-γ ≈ 4.49");
}
