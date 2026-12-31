#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[dependencies]
num-bigint = "0.4"
[profile.dev]
opt-level = 3
---
//! The number of layers of the uniform layered sorting network `Uniform.topLayered n`
//! (`AKS/Uniform/Top.lean`) on `n = 2^k` wires, against the depth bound `2095 k`.
//! Mirrors the Lean definitions: `bagCard` by its recurrence with the exact fringe
//! `floor(2^k 182^t 35^l / (202 · 625^t · 4^l))`; `numStages` as the least `t` with
//! `γc · capacity k t (k - 2) < 1`, `γc = 16/1225`; stage `t`'s union pads every bag to
//! `dmax` over the levels `l ≤ k` of the separator's layers at `m = bagCard / 2`
//! (`sepAllLayered`: `903` layers when `m ≥ X₀ H` and `γmin ≤ γₑ`, else bitonic sort on `2m`
//! wires, `tri (clog 2m)` layers); the finishing sort has `6` layers.
//! Usage: `layer-count.rs kmin kmax`.
use num_bigint::BigUint;

fn sub(a: u128, b: u128) -> u128 { a.saturating_sub(b) }
fn big(x: u128) -> BigUint { BigUint::from(x) }
fn pw(b: u32, e: usize) -> BigUint { BigUint::from(b).pow(e as u32) }
fn clog2(n: u128) -> u32 { if n <= 1 { 0 } else { 128 - (n - 1).leading_zeros() } }
fn tri(c: u32) -> u64 { (c as u64) * (c as u64 + 1) / 2 }

const X0H: u128 = 7362 * 4063232;

fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (kmin, kmax) = (a[0], a[1]);
    println!("k  stages  layers  stages*903+6  2095k  maxBitonicD");
    for k in kmin..=kmax {
        // numStages: least t with 16 · 2^k · 182^t · 35^(k-2) < 1225 · 625^t · 4^(k-2)
        let mut ns = 0;
        loop {
            let lhs = big(16) * (big(1) << k) * pw(182, ns) * pw(35, k - 2);
            let rhs = big(1225) * pw(625, ns) * pw(4, k - 2);
            if lhs < rhs { break; }
            ns += 1;
        }
        let fr = |t: usize, l: usize, s: u128| -> u128 {
            if l == 0 { 0 } else if k <= l + 1 { s / 2 } else {
                let q = (big(1) << k) * pw(182, t) * pw(35, l) / (big(202) * pw(625, t) * pw(4, l));
                u128::try_from(q.min(big(1) << (k + 1))).unwrap() // only compared with sizes ≤ 2^k
            }
        };
        let w = k + 2;
        let mut card = vec![0u128; w];
        card[0] = 1u128 << k;
        let mut total: u64 = 0;
        let mut maxbit: u64 = 0;
        for t in 0..ns {
            let mut d: u64 = 0;
            for l in 0..=k {
                let m = card[l] / 2;
                // γmin ≤ γₑ: 2m · 625^t 4^l ≤ 2^k 182^t 35^l
                let gok = big(2 * m) * pw(625, t) * pw(4, l) <= (big(1) << k) * pw(182, t) * pw(35, l);
                assert!(gok || m == 0, "γ fails k={k} t={t} l={l}");
                let layers = if m >= X0H { 903 } else { let b = tri(clog2(2 * m)); maxbit = maxbit.max(b); b };
                d = d.max(layers);
            }
            total += d;
            let f: Vec<u128> = (0..w).map(|l| fr(t, l, card[l])).collect();
            let mut nc = vec![0u128; w];
            for l in 0..w {
                let fc = if l + 1 <= k { 2 * sub(card[l + 1], 2 * sub(card[l + 1] / 2, f[l + 1])) } else { 0 };
                let fp = if l == 0 { sub(card[0], 2 * sub(card[0] / 2, f[0])) } else { sub(card[l - 1] / 2, f[l - 1]) };
                nc[l] = fc + fp;
            }
            card = nc;
        }
        total += 6;
        println!("{k} {ns} {total} {} {} {maxbit}", ns as u64 * 903 + 6, 2095 * k);
    }
}
