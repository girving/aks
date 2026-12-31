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
//! Where the bag tree's slack is: at a separator `(γ, ε)` and depth `S`, the depth constant
//! `S · ln(2A)/ln(1/ν)` at the best `A`, which constraint binds, the terms of `hC4_eq1`, and the
//! constant with each constraint or term removed (`Params`, `AKS/Bags/Params.lean`).
//! Usage: `rust/bag-slack.rs G ε S`, e.g. `359 0.0033245 903`; or, re-optimizing `γ` (and the
//! least `ε` the separator allows) for each drop, `rust/bag-slack.rs X₀ c p:l:a ...` as for
//! `rust/search-damped.rs`.
#[path = "constants/bag.rs"] mod bag;
#[path = "constants/sep.rs"] mod sep;

/// `mu`: sizes proved `≤ μ·cap` for the best `μ ∈ (0, 1]`, which scales the size-derived terms
/// of `hC4_eq1` (`ε/(2A)` and both `1/(8A³−2A)`); `μ (ν − 1/(2A) − 1/(2A−1)) ≥ 4γA`, and leaf
/// children need `4 ≤ μ (ν − 1/(2A)) ν/γc`.
fn nu_mu(a: f64, g: f64, e: f64) -> f64 {
    let x = 2.0 * e * a;
    if x * x >= 1.0 { return 2.0; }
    let gc = g.max(1.0 / (a * a));
    let p = 1.0 / (8.0 * a * a * a - 2.0 * a);
    let mut best = 2.0f64;
    for i in 1..=1000 {
        let mu = i as f64 / 1000.0;
        let mut v = 4.0 * g * a / mu + 0.5 / a + 1.0 / (2.0 * a - 1.0);
        // leaf: μ ν² − μ ν/(2A) ≥ 4γc
        let h = 0.25 / a;
        v = v.max(h + (h * h + 4.0 * gc / mu).sqrt());
        v = v.max(2.0 * a * e + 1.0 / a);
        let eq1 = (2.0 * g * e * a + e * g / a + mu * e / (2.0 * a)
            + 2.0 * g * e * a / (1.0 - x * x) + 2.0 * mu * p + g / a) / g;
        v = v.max(eq1);
        best = best.min(v);
    }
    best
}

/// `ν` bounds with optional drops: `drop` names a constraint or an `eq1:k` term.
fn nu(a: f64, g: f64, e: f64, drop: &str) -> f64 {
    if drop == "mu" { return nu_mu(a, g, e); }
    let x = 2.0 * e * a;
    if x * x >= 1.0 { return 2.0; }
    let terms = [2.0 * g * e * a, e * g / a, e / (2.0 * a), 2.0 * g * e * a / (1.0 - x * x),
        2.0 / (8.0 * a * a * a - 2.0 * a), g / a];
    let eq1: f64 = terms.iter().enumerate()
        .filter(|(i, _)| drop != format!("eq1:{i}")).map(|(_, t)| t).sum::<f64>() / g;
    let mut v: f64 = 0.0;
    // `odd:x`: `hC3` as `4γA + (1/2 + x)/A` and no `hleaf` (the odd items cost `x/A`)
    let odd: Option<f64> = drop.strip_prefix("odd:").map(|x| x.parse().unwrap());
    match odd {
        Some(x) => v = v.max(4.0 * g * a + (0.5 + x) / a),
        None => {
            if drop != "hC3" { v = v.max(4.0 * g * a + 0.5 / a + 1.0 / (2.0 * a - 1.0)); }
            if drop != "hleaf" {
                let c = 4.0 * g.max(1.0 / (a * a)); let h = 0.25 / a;
                v = v.max(h + (h * h + c).sqrt());
            }
        }
    }
    if drop != "hC4_gt1" { v = v.max(2.0 * a * e + 1.0 / a); }
    if drop != "hC4_eq1" { v = v.max(eq1); }
    v
}

fn st(a: f64, g: f64, e: f64, drop: &str) -> f64 {
    let n = nu(a, g, e, drop);
    if n < 1.0 { (2.0 * a).ln() / (1.0 / n).ln() } else { f64::INFINITY }
}

fn best(g: f64, e: f64, drop: &str) -> (f64, f64) {
    // coarse scan then golden section (the objective can have several local minima)
    let mut a0 = 3.0; let mut v0 = f64::INFINITY;
    let mut a = 2.0;
    while a < 400.0 { let v = st(a, g, e, drop); if v < v0 { v0 = v; a0 = a; } a *= 1.002; }
    let (mut lo, mut hi) = (a0 / 1.01, a0 * 1.01);
    for _ in 0..100 {
        let m1 = lo + (hi - lo) * 0.381966; let m2 = lo + (hi - lo) * 0.618034;
        if st(m1, g, e, drop) <= st(m2, g, e, drop) { hi = m2 } else { lo = m1 }
    }
    let a = (lo + hi) / 2.0;
    (a, st(a, g, e, drop))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() > 3 { return joint(&args); }
    let v: Vec<f64> = args.iter().map(|s| s.parse().unwrap()).collect();
    let (g, e, s) = (1.0 / v[0], v[1], v[2]);
    let (a, l) = best(g, e, "");
    println!("γ=1/{} ε={} S={}: best A={:.3} ν={:.4} stages={:.4} C≈{:.1}", v[0], e, s, a,
        nu(a, g, e, ""), l, l * s);
    let t = bag::nu_terms(a, g, e).unwrap();
    for (n, x) in t { println!("  {n:8} needs ν ≥ {x:.4}"); }
    let x = 2.0 * e * a;
    let terms = [("2γεA", 2.0 * g * e * a), ("εγ/A", e * g / a), ("ε/(2A)", e / (2.0 * a)),
        ("2γεA/(1-x²)", 2.0 * g * e * a / (1.0 - x * x)), ("2/(8A³-2A)", 2.0 / (8.0 * a * a * a - 2.0 * a)),
        ("γ/A", g / a)];
    println!("  hC4_eq1 terms (÷γ, contribution to ν):");
    for (n, t) in terms { println!("    {n:12} {:.4}", t / g); }
    println!("  dropping one constraint or term (best A again):");
    let base = l * s;
    for d in ["hC3", "hC4_gt1", "hleaf", "hC4_eq1", "eq1:0", "eq1:1", "eq1:2", "eq1:3", "eq1:4", "eq1:5"] {
        let (a2, l2) = best(g, e, d);
        println!("    {d:8} A={a2:7.3} C≈{:7.1} ({:+.1}%)", l2 * s, 100.0 * (l2 * s / base - 1.0));
    }
}

/// Re-optimize `γ` (with the separator's least `ε`) and `A` for each drop.
fn joint(args: &[String]) {
    let x0: u64 = args[0].parse().unwrap();
    let c: u64 = args[1].parse().unwrap();
    let rounds: Vec<(u64, u64, u64)> = args[2..].iter().map(|s| {
        let v: Vec<u64> = s.split(':').map(|x| x.parse().unwrap()).collect();
        (v[0], v[1], v[2])
    }).collect();
    let mut rhi = 1u64 << c;
    for &(p, _, a) in &rounds { rhi = rhi.min((p + 1) << a); }
    let rlo = 128 * x0 * (rhi / 2) / (65 * x0 + 64);
    let s = (c * (c + 1) / 2 + rounds.iter().map(|&(_, l, a)| l * a + l * (l + 1) / 2).sum::<u64>()) as f64;
    let sp = sep::Sep { p: rounds.iter().map(|r| r.0 as f64).collect(), rlo: rlo as f64, grp: vec![] };
    let beta: Vec<f64> = (0..sp.t()).map(|t| sp.beta(t)).collect();
    let run = |d: &str| {
        let mut b = (f64::INFINITY, 0.0, 0.0, 0.0);
        let mut gi = 50.0;
        while gi < 5000.0 {
            let g = 1.0 / gi;
            let e = sp.eps_min(g, &beta);
            if e < 0.5 {
                let (a, l) = best(g, e, d);
                if l * s < b.0 { b = (l * s, gi, e, a); }
            }
            gi *= 1.003;
        }
        b
    };
    let base = run("");
    println!("S={s}: C≈{:.1} at G≈{:.0} ε={:.4e} A={:.3}", base.0, base.1, base.2, base.3);
    for d in ["hC3", "hC4_gt1", "hleaf", "hC4_eq1", "eq1:0", "eq1:1", "eq1:2", "eq1:3", "eq1:4", "eq1:5",
              "odd:2", "odd:1", "odd:0.5", "odd:0.25", "odd:0", "mu"] {
        let r = run(d);
        println!("  drop {d:8} C≈{:7.1} ({:+.1}%) G≈{:.0} A={:.2}", r.0, 100.0 * (r.0 / base.0 - 1.0), r.1, r.3);
    }
}
