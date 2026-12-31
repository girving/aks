#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
---
//! The bag sizes `bagCard p k t l` of `AKS/Bags/Sizes.lean` are the same for every input, so the
//! capacity invariant `bagCard ≤ capacity = 2^k ν^t A^l` is arithmetic on a recurrence. This
//! simulates it and finds the least `ν` for which it holds at every `k` tested, to compare with
//! the `ν` that `hC3`, `hleaf` and `hC4_eq1` demand.
//! Usage: `rust/bag-sizes.rs G A [kmin kmax]`, e.g. `359 13.4375`.

fn split_parent(s: u128, f: u128) -> u128 { s - 2 * (s / 2).saturating_sub(f) }
fn split_child(s: u128, f: u128) -> u128 { (s / 2).saturating_sub(f) }

/// Max over stages and levels of `bagCard / capacity` (and where), for one `k`.
fn worst(k: usize, g: f64, a: f64, nu: f64) -> (f64, usize, usize, u128) {
    let gc = g.max(1.0 / (a * a));
    let cap = |t: usize, l: usize| (k as f64).exp2() * nu.powi(t as i32) * a.powi(l as i32);
    let mut sz = vec![0u128; k + 2];
    sz[0] = 1u128 << k;
    let mut w = (0.0, 0, 0, 0);
    let mut t = 0;
    while gc * cap(t, k - 2) >= 1.0 {
        let f: Vec<u128> = (0..=k + 1).map(|l| {
            if l == 0 { 0 } else if k <= l + 1 { sz[l] / 2 } else { (g * cap(t, l)).floor() as u128 }
        }).collect();
        let mut nz = vec![0u128; k + 2];
        for l in 0..=k {
            let fc = if l + 1 <= k { 2 * split_parent(sz[l + 1], f[l + 1]) } else { 0 };
            let fp = if l == 0 { split_parent(sz[0], f[0]) } else { split_child(sz[l - 1], f[l - 1]) };
            nz[l] = fc + fp;
        }
        sz = nz;
        t += 1;
        for l in 0..=k {
            let r = sz[l] as f64 / cap(t, l);
            if r > w.0 { w = (r, t, l, sz[l]); }
        }
        if t > 100000 { break; }
    }
    w
}

fn main() {
    let v: Vec<f64> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (g, a) = (1.0 / v[0], v[1]);
    let (kmin, kmax) = (*v.get(2).unwrap_or(&10.0) as usize, *v.get(3).unwrap_or(&80.0) as usize);
    let hc3 = 4.0 * g * a + 2.5 / a;
    println!("γ=1/{} A={}: hC3 needs ν ≥ {:.4} (4γA = {:.4}, 1/(2A) = {:.4}, 2/A = {:.4})",
        v[0], a, hc3, 4.0 * g * a, 0.5 / a, 2.0 / a);
    // least ν keeping bagCard ≤ capacity for every k in range
    let ok = |nu: f64| (kmin..=kmax).all(|k| worst(k, g, a, nu).0 <= 1.0);
    let (mut lo, mut hi) = (0.01f64, 0.999f64);
    if !ok(hi) { println!("fails even at ν = {hi}"); return; }
    for _ in 0..40 { let m = (lo + hi) / 2.0; if ok(m) { hi = m } else { lo = m } }
    println!("least ν with bagCard ≤ capacity for k ∈ [{kmin}, {kmax}]: {hi:.4}");
    // how often are bag counts odd, and how big are those bags relative to capacity?
    let (mut odd, mut tot, mut oddmax) = (0u64, 0u64, 0.0f64);
    for k in kmin..=kmax { let (o, n, m) = parity(k, g, a, hi); odd += o; tot += n; oddmax = oddmax.max(m); }
    println!("nonempty bag counts: {tot}, odd: {odd}, max ratio among odd: {oddmax:.4}");
    for k in [kmin, (kmin + kmax) / 2, kmax] {
        let w = worst(k, g, a, hi);
        println!("  k={k}: worst ratio {:.4} at t={} l={} (count {})", w.0, w.1, w.2, w.3);
    }
}

/// Number of (stage, level) pairs with odd nonzero counts, of nonzero counts, and the largest
/// `bagCard / capacity` among the odd ones.
fn parity(k: usize, g: f64, a: f64, nu: f64) -> (u64, u64, f64) {
    let gc = g.max(1.0 / (a * a));
    let cap = |t: usize, l: usize| (k as f64).exp2() * nu.powi(t as i32) * a.powi(l as i32);
    let mut sz = vec![0u128; k + 2];
    sz[0] = 1u128 << k;
    let (mut o, mut n, mut m) = (0u64, 0u64, 0.0f64);
    let mut t = 0;
    while gc * cap(t, k - 2) >= 1.0 {
        let f: Vec<u128> = (0..=k + 1).map(|l| {
            if l == 0 { 0 } else if k <= l + 1 { sz[l] / 2 } else { (g * cap(t, l)).floor() as u128 }
        }).collect();
        let mut nz = vec![0u128; k + 2];
        for l in 0..=k {
            let fc = if l + 1 <= k { 2 * split_parent(sz[l + 1], f[l + 1]) } else { 0 };
            let fp = if l == 0 { split_parent(sz[0], f[0]) } else { split_child(sz[l - 1], f[l - 1]) };
            nz[l] = fc + fp;
        }
        sz = nz;
        t += 1;
        for l in 0..=k {
            if sz[l] > 0 {
                n += 1;
                if sz[l] % 2 == 1 { o += 1; m = m.max(sz[l] as f64 / cap(t, l)); }
            }
        }
    }
    (o, n, m)
}
