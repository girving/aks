#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
[dependencies]
num-rational = "0.4"
num-bigint = "0.4"
num-traits = "0.2"
---
//! The LPS block separator with early rounds on groups of rows (model only, `docs/constants.md`).
//! Sorting `2^c` rows is sorting groups of `2^(c−j)` and then merging groups, so round `t` can
//! run on groups of `2^(c − j_t)` rows (independent copies of the round) with `j_t`
//! nonincreasing and `j_{T−1} = 0`: the sorts and merges outside the rounds still cost
//! `c(c+1)/2`, round `t` merges runs of `2^(c − j_t − l_t)`, and its rounding error grows by
//! `2^j_t` (damped by the later rounds in `Q`, but not in the shift `Δ` for small densities).
//! Usage: `rust/search-groups.rs X₀ c p:l ...`, e.g. `4094 23 4093:12 509:9 61:6 61:6`.

#[path = "constants/bag.rs"] mod bag;
#[path = "constants/sep.rs"] mod sep;
use bag::{best_a, stages};
use sep::Sep;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let x0: u64 = args[0].parse().unwrap();
    let c: u64 = args[1].parse().unwrap();
    let rounds: Vec<(u64, u64)> = args[2..].iter().map(|s| {
        let v: Vec<u64> = s.split(':').map(|x| x.parse().unwrap()).collect();
        (v[0], v[1])
    }).collect();
    let t = rounds.len();
    let mut rhi = 1u64 << c;
    for &(p, l) in &rounds { rhi = rhi.min((p + 1) << (c - l)); }
    let h = rhi / 2;
    let rlo = (128 * x0 * h / (65 * x0 + 64)) as f64;
    let p: Vec<f64> = rounds.iter().map(|r| r.0 as f64).collect();
    let base = Sep { p: p.clone(), rlo, grp: vec![] };
    let beta: Vec<f64> = (0..t).map(|i| ((base.beta(i) * 1e7).ceil() + 1.0) / 1e7).collect();
    let mut res = Vec::new();
    // nonincreasing j, last 0, each round keeps runs of at least 2^4
    let jmax = 12u64;
    let mut js = vec![0u64; t];
    loop {
        let ok = (1..t).all(|i| js[i] <= js[i - 1]) && js[t - 1] == 0
            && (0..t).all(|i| c >= js[i] + rounds[i].1 + 4);
        if ok {
            let s = c * (c + 1) / 2 + (0..t).map(|i| {
                let (l, a) = (rounds[i].1, c - js[i] - rounds[i].1);
                l * a + l * (l + 1) / 2
            }).sum::<u64>();
            let cfg = Sep { p: p.clone(), rlo, grp: js.iter().map(|&j| (1u64 << j) as f64).collect() };
            let mut best = (f64::INFINITY, 0u64);
            for gi in 32..4000u64 {
                let g = 1.0 / gi as f64;
                let e = cfg.eps_min(g, &beta) * 1.000001;
                if e > 0.5 { continue; }
                let k = cfg.kappa(g, &beta);
                // the plain small-density conditions, with the best `p₀ = γ/m` and `ε` up to 1% above
                let fits = (0..100).any(|i| {
                    let e2 = e * (1.0 + i as f64 * 1e-4);
                    [2u64, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 128].iter()
                        .any(|&m| cfg.ok(e2, g, k, g / m as f64, &beta, 1e-12))
                });
                if !fits { continue; }
                let am = best_a(g, e);
                let st = stages(am, g, e) * s as f64;
                if st < best.0 { best = (st, gi); }
            }
            res.push((best.0, s, js.clone(), best.1));
        }
        // next tuple
        let mut i = 0;
        while i < t { js[i] += 1; if js[i] <= jmax { break; } js[i] = 0; i += 1; }
        if i == t { break; }
    }
    res.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    println!("rounds {:?}, c = {c}, Rlo = {rlo}", rounds);
    for r in res.iter().take(10) {
        println!("C≈{:.0} depth {} groups 2^j = {:?} G={}", r.0, r.1, r.2, r.3);
    }
    if let Some(r) = res.iter().find(|r| r.2.iter().all(|&j| j == 0)) {
        println!("whole blocks: C≈{:.0} depth {} G={}", r.0, r.1, r.3);
    }
}
