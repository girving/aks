#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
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
//! floating point with a margin; Lean checks them exactly.
//! Usage: `rust/search-damped.rs X₀ c p:l:a ...`, e.g. `4094 23 4093:12:11 509:9:14 61:6:17 61:6:17`.

fn nu_f(a: f64, g: f64, e: f64) -> f64 {
    let x = 2.0 * e * a;
    if x * x >= 1.0 { return 2.0; }
    (4.0 * g * a + 2.5 / a)
        .max(2.0 * a * e + 1.0 / a)
        .max(4.5 / a)
        .max((2.0 * g * e * a + e * g / a + e / (2.0 * a) + 2.0 * g * e * a / (1.0 - x * x)
            + 2.0 / (8.0 * a * a * a - 2.0 * a) + g / a) / g)
}

fn stages(a: f64, g: f64, e: f64) -> f64 {
    let nu = nu_f(a, g, e);
    if nu < 1.0 { (2.0 * a).ln() / (1.0 / nu).ln() } else { f64::INFINITY }
}

fn amin(g: f64, e: f64) -> f64 {
    let (mut lo, mut hi) = (3.0f64, 100.0f64);
    for _ in 0..80 {
        let m1 = lo + (hi - lo) * 0.381966;
        let m2 = lo + (hi - lo) * 0.618034;
        if stages(m1, g, e) <= stages(m2, g, e) { hi = m2 } else { lo = m1 }
    }
    (lo + hi) / 2.0
}

struct Cfg { p: Vec<f64>, rlo: f64 }

impl Cfg {
    fn t(&self) -> usize { self.p.len() }
    fn b(&self) -> f64 { self.p.iter().map(|&p| 4.0 * p / (p + 1.0).powi(2)).product() }
    fn beta(&self, t: usize) -> f64 { 2.0 * self.p[t].sqrt() / (self.p[t] + 1.0) }
    fn dl(&self, t: usize) -> f64 { (self.p[t] + 2.0) / (2.0 * self.rlo) }
    fn delta(&self) -> f64 { (0..self.t()).map(|t| self.dl(t)).sum() }
    fn dlast(&self) -> f64 { self.dl(self.t() - 1) }
    fn sg(&self) -> f64 { 2.0 / self.rlo }
    fn q(&self, bu: &[f64]) -> f64 {
        let t = self.t();
        (0..t - 1).map(|k| self.dl(k) * (k + 1..t).map(|s| bu[s]).product::<f64>()).sum()
    }
    fn eps_min(&self, g: f64, bu: &[f64]) -> f64 {
        let gp = g * (1.0 - 1.0 / self.rlo);
        let a = (self.q(bu) / gp.sqrt() + (self.b() * (1.0 - gp)).sqrt()).powi(2);
        let l = 4.0 * (self.sg() + self.dlast());
        (l + (l * l + 16.0 * gp * a).sqrt()) / (8.0 * gp)
    }
    /// Every rational condition of `SepCfg`, with slack `m` on each side.
    fn ok(&self, e: f64, g: f64, k: f64, p0: f64, bu: &[f64], m: f64) -> bool {
        let b = self.b();
        let gp = g * (1.0 - 1.0 / self.rlo);
        let (sg, dt, dl) = (self.sg(), self.delta(), self.dlast());
        let q = self.q(bu);
        let le = |x: f64, y: f64| x * (1.0 + m) <= y * (1.0 - m);
        (0..self.t()).all(|t| 4.0 * self.p[t] * (1.0 + m) <= bu[t] * bu[t] * (self.p[t] + 1.0).powi(2))
            && p0 <= gp * (1.0 - m)
            && gp - sg - dt > 0.0
            && le(b, 4.0 * e * (gp - sg - dt))
            && le(b * (1.0 - p0) + 4.0 * e * e * p0, 4.0 * e * (gp - sg - dt - p0 + 2.0 * e * p0))
            && le((1.0 + 1.0 / k) * q * q + (1.0 + k) * b * p0 * (1.0 - p0),
                4.0 * e * p0 * (gp - sg - dl - p0) + 4.0 * e * e * p0 * p0)
            && le((1.0 + 1.0 / k) * q * q / gp + (1.0 + k) * b * (1.0 - gp) + 4.0 * e * (sg + dl),
                4.0 * e * e * gp)
            && le((1.0 + k) * b, 4.0 * e * (1.0 - e))
    }
}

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
    let cfg = Cfg { p: rounds.iter().map(|r| r.0 as f64).collect(), rlo: rlo as f64 };
    let beta: Vec<f64> = (0..cfg.t()).map(|t| cfg.beta(t)).collect();
    let bu: Vec<f64> = beta.iter().map(|b| ((b * 1e7).ceil() + 1.0) / 1e7).collect();
    let mut best = (f64::INFINITY, 0u64, 0.0, 0.0);
    for gi in 32..20000u64 {
        let g = 1.0 / gi as f64;
        let e = cfg.eps_min(g, &beta) * 1.000001;
        if e > 0.5 { continue; }
        let am = amin(g, e);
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
                if cfg.ok(e, g, k, p0, &bu, 1e-9) { chosen = Some((e, m)); break 'outer; }
            }
        }
        let Some((e, m)) = chosen else { continue };
        let a16 = (amin(g, e) * 16.0).round() as i64;
        for ai in a16 - 24..=a16 + 24 {
            let af = ai as f64 / 16.0;
            let nu = ((nu_f(af, g, e) * (1.0 + 1e-9)) * 1e4).ceil() / 1e4;
            if nu >= 1.0 || 4.5 > nu * af { continue; }
            let lr = (2.0 * af).ln() / (1.0 / nu).ln();
            let mut br = (u64::MAX, 1u64);
            for bb in 1..=400u64 {
                let aa = (lr * bb as f64 * (1.0 + 1e-12)).ceil() as u64;
                if (aa as f64) * (br.1 as f64) < (br.0 as f64) * (bb as f64) { br = (aa, bb); }
            }
            let cc = ((br.0 as f64 / br.1 as f64) * s as f64 - 1e-9).ceil() as u64;
            out.push((cc, gi, e, k, m, ai, nu, br));
        }
    }
    out.sort_by(|x, y| x.0.cmp(&y.0).then(x.7.1.cmp(&y.7.1)));
    println!("βu = {:?}", bu);
    for x in out.iter().take(8) {
        println!("C={} G={} ε={:.7} κ={:.4} p₀=1/({}·{}) A={}/16 ν={:.4} ratio={}/{}",
                 x.0, x.1, x.2, x.3, x.1, x.4, x.5, x.6, x.7.0, x.7.1);
    }
}
