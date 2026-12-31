#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
---
//! Chains of primes `q ≡ 5 (mod 8)` with ratio at most `65/64`, for `AKS/PrimeGap/SmallGap.lean`.
//!
//! 1. The threshold: the least `N` such that every `n ≥ N` (checked up to `2^20`) has such a prime
//!    in `(n, 65 n / 64]`.
//! 2. Below `2^14`: a greedy chain of primes (trial division in Lean).
//! 3. From there to `2^96`: certificates `(q, s, j, a)` for `q = 4 s P + 1`, where for `j > 0`, `P`
//!    is the prime `j - 1` places back in the list of proved primes (newest first): the primes in
//!    `(97, 2^14)`, then the certified ones; for `j = 0`, `P = 1`; `s` is odd and 97-smooth, and `a` passes Lucas's
//!    test with factors `2, smoothFac s, P`. Greedy: each step the largest valid `q`.
//!
//! Usage: `prime-chain.rs OUTDIR` writes `small.txt`, `certs.txt` and the Lean data files
//! `Base.lean` (the base primes used, newest first), `C0.lean`, … (500 certificates each) and
//! their checks `K0.lean`, … for `AKS/PrimeGap/Certs/`.

const SMALL: [u128; 25] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97];

fn mulmod(a: u128, b: u128, m: u128) -> u128 {
    if m < (1u128 << 64) { return (a % m) * (b % m) % m; }
    // m < 2^100: split b into 28-bit limbs, a < 2^100, so a * limb < 2^128.
    let (mut r, a) = (0u128, a % m);
    let mut i = 4;
    while i > 0 {
        i -= 1;
        let limb = (b >> (28 * i)) & ((1 << 28) - 1);
        r = (r << 28) % m;
        r = (r + a * limb % m) % m;
    }
    r
}
fn powmod(mut b: u128, mut e: u128, m: u128) -> u128 {
    let mut r = 1 % m;
    b %= m;
    while e > 0 { if e & 1 == 1 { r = mulmod(r, b, m); } b = mulmod(b, b, m); e >>= 1; }
    r
}
fn probable_prime(n: u128) -> bool {
    if n < 2 { return false; }
    for &p in &SMALL { if n % p == 0 { return n == p; } }
    let (mut d, mut s) = (n - 1, 0);
    while d % 2 == 0 { d /= 2; s += 1; }
    'w: for &a in &[2u128, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] {
        let mut x = powmod(a, d, n);
        if x == 1 || x == n - 1 { continue; }
        for _ in 1..s { x = mulmod(x, x, n); if x == n - 1 { continue 'w; } }
        return false;
    }
    true
}
/// Prime factors of `s` if it is 97-smooth.
fn smooth(mut s: u128) -> Option<Vec<u128>> {
    let mut f = vec![];
    for &p in &SMALL { if s % p == 0 { f.push(p); while s % p == 0 { s /= p; } } }
    if s == 1 { Some(f) } else { None }
}
/// The least `a` passing Lucas's test for `q` with prime factors `fs` of `q - 1`.
fn root(q: u128, fs: &[u128]) -> Option<u128> {
    (2..200u128).find(|&a| powmod(a, (q - 1) / 2, q) == q - 1
        && fs.iter().all(|&f| f == 2 || powmod(a, (q - 1) / f, q) != 1))
}

fn main() {
    let out = std::env::args().nth(1).expect("OUTDIR");
    // 1. Threshold.
    let lim = 1usize << 20;
    let mut comp = vec![false; lim * 2];
    for i in 2..comp.len() { if !comp[i] { let mut j = i * i; while j < comp.len() { comp[j] = true; j += i; } } }
    let good = |p: usize| p >= 2 && !comp[p] && p % 8 == 5;
    let mut ps: Vec<usize> = (0..comp.len()).filter(|&p| good(p)).collect();
    ps.sort();
    let mut thr = 1;
    for n in 1..lim {
        // least prime > n
        let i = ps.partition_point(|&p| p <= n);
        if 64 * ps[i] > 65 * n { thr = n + 1; }
    }
    eprintln!("threshold {thr}");
    // 2. Greedy chain below 2^14.
    let mut small = vec![];
    let mut cur = thr;
    loop {
        let hi = 65 * cur / 64;
        let p = *ps.iter().filter(|&&p| p > cur && p <= hi).max().expect("gap");
        if p >= 1 << 14 { break; }
        small.push(p); cur = p;
    }
    eprintln!("small chain {} primes, {}..{}", small.len(), small[0], small.last().unwrap());
    // 3. Certificates.
    let smooths: Vec<(u128, Vec<u128>)> = (1..20000u128).step_by(2)
        .filter_map(|s| smooth(s).map(|f| (s, f))).collect();
    // Proved primes, oldest first: trial-division primes, then certified ones.
    let mut chain: Vec<u128> = (98..1usize << 14).filter(|&p| !comp[p]).map(|p| p as u128).collect();
    let mut certs = vec![];
    let target = 1u128 << 96;
    let mut t = *small.last().unwrap() as u128;
    while t < target {
        let hi = 65 * t / 64;
        let mut best: Option<(u128, u128, usize, u128)> = None;
        for (s, fs) in &smooths {
            let q = 4 * s + 1;
            if q > t && q <= hi && best.map_or(true, |b| q > b.0) && probable_prime(q) {
                let mut f = vec![2u128]; f.extend(fs.iter().copied());
                if let Some(a) = root(q, &f) { best = Some((q, *s, 0, a)); }
            }
            // P with 4 s P + 1 in (t, hi], P > 97, scan P from the top down.
            let pmax = (hi - 1) / (4 * s);
            let mut i = chain.partition_point(|&p| p <= pmax);
            while i > 0 {
                i -= 1;
                let p = chain[i];
                let q = 4 * s * p + 1;
                if p <= 97 || q <= t { break; }
                if best.map_or(false, |b| q <= b.0) { break; }
                if !probable_prime(q) { continue; }
                let mut f = vec![2u128]; f.extend(fs.iter().copied()); f.push(p);
                if let Some(a) = root(q, &f) { best = Some((q, *s, chain.len() - i, a)); break; }
            }
        }
        let (q, s, j, a) = best.expect("no certificate");
        let pv = if j == 0 { 0 } else { chain[chain.len() - j] };
        chain.push(q); certs.push((q, s, pv, a)); t = q;
    }
    eprintln!("certs {} , last {}, max offset {}", certs.len(), t, certs.iter().map(|c| c.1).max().unwrap());
    // Keep only the base primes some certificate uses, and index against that list.
    let mut base: Vec<u128> = certs.iter().map(|c| c.2).filter(|&p| p != 0 && p < 1 << 14).collect();
    base.sort(); base.dedup();
    let mut proved = base.clone(); // oldest first
    let certs: Vec<(u128, u128, usize, u128)> = certs.iter().map(|&(q, s, pv, a)| {
        let j = if pv == 0 { 0 } else { proved.len() - proved.iter().rposition(|&x| x == pv).unwrap() };
        proved.push(q);
        (q, s, j, a)
    }).collect();
    eprintln!("base primes used {}, max offset {}", base.len(), certs.iter().map(|c| c.2).max().unwrap());
    let w = |name: &str, s: String| std::fs::write(format!("{out}/{name}"), s).unwrap();
    w("small.txt", format!("{thr}\n{}\n", small.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(" ")));
    w("certs.txt", certs.iter().map(|(q, s, j, a)| format!("{q} {s} {j} {a}\n")).collect());
    let base: Vec<String> = base.iter().rev().map(|p| p.to_string()).collect();
    let rows: Vec<String> = base.chunks(14).map(|r| format!("  {}", r.join(", "))).collect();
    w("Base.lean", format!("module
/-
  # Base Primes for the Certificate Chain

  The primes in `(97, 2^14)` that some certificate uses, largest first, from `rust/prime-chain.rs`;
  each is checked by trial division in `AKS/PrimeGap/SmallGap.lean`.
-/

public import AKS.PrimeGap.Lucas

@[expose] public section

namespace PrimeGap

/-- Primes in `(97, 2^14)`, largest first. -/
def basePrimes : List ℕ := [
{}]

end PrimeGap

end
", rows.join(",\n")));
    let nfiles = certs.len().div_ceil(500);
    for k in 0..nfiles {
        let imports: String = (0..=k).map(|i| format!("public import AKS.PrimeGap.Certs.C{i}\n")).collect();
        let prev: Vec<String> = (0..k).rev().map(|i| format!("certs{i}")).collect();
        w(&format!("K{k}.lean"), format!("module
/-
  # Checking Prime Certificates File {k}

  A separate module per file, so the kernel checks all files in parallel.
-/

public import AKS.PrimeGap.Certs.Base
{imports}
@[expose] public section

namespace PrimeGap

theorem certs{k}_ok : walk (before basePrimes [{}]) certs{k} = true := by decide +kernel

end PrimeGap

end
", prev.join(", ")));
    }
    for (k, chunk) in certs.chunks(500).enumerate() {
        let (lo, hi) = (500 * k, 500 * k + chunk.len() - 1);
        let body: Vec<String> = chunk.iter().map(|(q, s, j, a)| format!("  ({q}, {s}, {j}, {a})")).collect();
        w(&format!("C{k}.lean"), format!("module
/-
  # Prime Certificates {lo} to {hi}

  Data for `AKS/PrimeGap/SmallGap.lean`, from `rust/prime-chain.rs`; checked there by the kernel.
-/

public import AKS.PrimeGap.Lucas

@[expose] public section

namespace PrimeGap

/-- `(q, s, j, a)`: see `certOK`. -/
def certs{k} : List (ℕ × ℕ × ℕ × ℕ) := [
{}]

end PrimeGap

end
", body.join(",\n")));
    }
}
