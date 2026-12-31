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
//! Exact parameters for the LPS block separator with per-round degrees (`LPS.SepCfg`,
//! `AKS/Separator/BlockFamily.lean`) at one configuration: first sort on `2^c` wires, round `t`
//! of degree `p_t + 1 ≤ 2^l_t` with runs up to `2^a_t`.
//!
//! Rows: `R ≤ 2H` with `2H = min(2^c, min_t (p_t + 1) 2^a_t)`; every size `2m ≥ 2 X₀ H` uses
//! `R ≥ Rlo = ⌊128 X₀ H / (65 X₀ + 64)⌋` rows. For each `γ = 1/G`: the least `ε` from `quad1`
//! (divided by `γ' = γ (1 − 1/Rlo)`) with the best `κ`; the best `A`; stages per level
//! `ln(2A)/ln(1/ν)` with `ν` the least value the bag-tree constraints allow. Then rational
//! candidates (ε on a `10⁻⁷` grid, κ and `ν` on `10⁻⁴`, `A` on `1/16`, `p₀ = 1/(G m)`) checked in
//! floating point, then confirmed in exact rationals (`rust/constants/`) before Lean checks them.
//! Usage: `rust/search-damped.rs X₀ c p:l:a ...`, e.g. `4094 23 4093:12:11 509:9:14 61:6:17 61:6:17`.

#[path = "constants/bag.rs"] mod bag;
#[path = "constants/sep.rs"] mod sep;
use bag::{best_a, nu_min, q, stages};
use sep::Sep;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let x0: u64 = args[0].parse().unwrap();
    let c: u64 = args[1].parse().unwrap();
    let rounds: Vec<(u64, u64, u64)> = args[2..].iter().map(|s| {
        let v: Vec<u64> = s.split(':').map(|x| x.parse().unwrap()).collect();
        (v[0], v[1], v[2])
    }).collect();
    let mut rhi = 1u64 << c;
    for &(p, _, a) in &rounds { rhi = rhi.min((p + 1) << a); }
    let h = rhi / 2;
    let rlo = 128 * x0 * h / (65 * x0 + 64);
    let s = c * (c + 1) / 2 + rounds.iter().map(|&(_, l, a)| l * a + l * (l + 1) / 2).sum::<u64>();
    let mut cb = 0u64;
    while (1u64 << cb) < 2 * x0 * h { cb += 1; }
    for &(p, l, _) in &rounds { assert!(p + 1 <= 1 << l && p < x0, "bad round {p}"); }
    let cfg = Sep { p: rounds.iter().map(|r| r.0 as f64).collect(), rlo: rlo as f64 };
    let beta: Vec<f64> = (0..cfg.t()).map(|t| cfg.beta(t)).collect();
    let bu: Vec<f64> = beta.iter().map(|b| ((b * 1e7).ceil() + 1.0) / 1e7).collect();
    let mut best = (f64::INFINITY, 0u64, 0.0, 0.0);
    for gi in 32..20000u64 {
        let g = 1.0 / gi as f64;
        let e = cfg.eps_min(g, &beta) * 1.000001;
        if e > 0.5 { continue; }
        let am = best_a(g, e);
        let st = stages(am, g, e);
        if st < best.0 { best = (st, gi, e, am); }
    }
    println!("depth {s}, H {h}, Rlo {rlo}, cb {cb} (cb(cb+1)/2 = {}); float optimum C≈{:.1} at G={} ε={:.6e} A={:.3}",
             cb * (cb + 1) / 2, best.0 * s as f64, best.1, best.2, best.3);
    let mut out = Vec::new();
    for gi in best.1.saturating_sub(60)..best.1 + 61 {
        let g = 1.0 / gi as f64;
        let gp = g * (1.0 - 1.0 / cfg.rlo);
        let kf = (cfg.q(&bu) / gp.sqrt()) / (cfg.b() * (1.0 - gp)).sqrt();
        let k = (kf * 1e4).round() / 1e4;
        let e0 = cfg.eps_min(g, &bu);
        let mut chosen = None;
        'outer: for i in 0..2000 {
            let e = (e0 * (1.0 + i as f64 * 1e-5) * 1e7).ceil() / 1e7;
            for m in [2u64, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 128] {
                let p0 = 1.0 / (gi * m) as f64;
                if cfg.ok(e, g, k, p0, &bu, 1e-12) { chosen = Some((e, m)); break 'outer; }
            }
        }
        let Some((e, m)) = chosen else { continue };
        let a16 = (best_a(g, e) * 16.0).round() as i64;
        for ai in a16 - 24..=a16 + 24 {
            let af = ai as f64 / 16.0;
            let nu = ((nu_min(af, g, e) * (1.0 + 1e-9)) * 1e4).ceil() / 1e4;
            if nu >= 1.0 || 4.5 > nu * af { continue; }
            let lr = (2.0 * af).ln() / (1.0 / nu).ln();
            out.push((lr * s as f64, gi, e, k, m, ai, nu));
        }
    }
    out.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap());
    let ps: Vec<u64> = rounds.iter().map(|r| r.0).collect();
    let mut conf = Vec::new();
    for &(_, gi, e, k, m, ai, nu) in out.iter().take(60) {
        let eq = q((e * 1e7).round() as i64, 10_000_000);
        let gq = q(1, gi as i64);
        let kq = q((k * 1e4).round() as i64, 10_000);
        let p0q = q(1, (gi * m) as i64);
        let buq: Vec<_> = bu.iter().map(|b| q((b * 1e7).round() as i64, 10_000_000)).collect();
        let aq = q(ai, 16);
        let nuq = q((nu * 1e4).round() as i64, 10_000);
        let bad_s = sep::check_exact(&ps, rlo, &eq, &gq, &kq, &p0q, &buq);
        let bad_b = bag::check_exact(&gq, &eq, &nuq, &aq);
        if !bad_s.is_empty() || !bad_b.is_empty() {
            eprintln!("G={gi} A={ai}/16 fails exactly: {bad_s:?} {bad_b:?}");
            continue;
        }
        let br = bag::ratio_exact(&nuq, &aq, 400);
        conf.push(((br.0 * s + br.1 - 1) / br.1, gi, e, k, m, ai, nu, br));
    }
    conf.sort_by(|x, y| x.0.cmp(&y.0).then(x.7.1.cmp(&y.7.1)));
    println!("βu = {:?}", bu);
    for x in conf.iter().take(8) {
        println!("C={} (exact) G={} ε={:.7} κ={:.4} p₀=1/({}·{}) A={}/16 ν={:.4} ratio={}/{}",
                 x.0, x.1, x.2, x.3, x.1, x.4, x.5, x.6, x.7.0, x.7.1);
    }
}
