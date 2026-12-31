#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
---
//! Parameters for the LPS block separator with damped rounding (`LPS.SepCfg`,
//! `AKS/Separator/BlockFamily.lean`) at one configuration `(p, T, a, l)`.
//!
//! For each `γ = 1/G`: the least `ε` from `quad1` divided by `γ'` with the best `κ`, at the worst
//! run length `Jlo` (`γ' = γ (1 − 1/Jlo)`, `δ = (p+2)/(2(p+1)Jlo)`, `σ = 2/((p+1)Jlo)`); the
//! best `A` by golden section; stages per level `ln(2A)/ln(1/ν)` with `ν` the least value the
//! bag-tree constraints allow (`scripts/constants/exact.py`). Then rational candidates (ε on a
//! `10⁻⁷` grid, κ and `ν` on `10⁻⁴`, `A` on `1/16`, `p₀ = 1/(G m)`) checked in floating point
//! with a margin; Lean checks them exactly. Usage: `rust/search-damped.rs p T a l`.

const X0: u64 = 2483;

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

struct Cfg { p: f64, t: usize, jlo: f64, b: f64, beta: f64 }

impl Cfg {
    fn d(&self) -> f64 { (self.p + 1.0) * self.jlo }
    fn dl(&self) -> f64 { (self.p + 2.0) / (2.0 * self.d()) }
    fn sg(&self) -> f64 { 2.0 / self.d() }
    fn q(&self, bu: f64) -> f64 { self.dl() * (0..self.t - 1).map(|j| bu.powi(j as i32 + 1)).sum::<f64>() }
    fn eps_min(&self, g: f64) -> f64 {
        let gp = g * (1.0 - 1.0 / self.jlo);
        let a = (self.q(self.beta) / gp.sqrt() + (self.b * (1.0 - gp)).sqrt()).powi(2);
        let l = 4.0 * (self.sg() + self.dl());
        (l + (l * l + 16.0 * gp * a).sqrt()) / (8.0 * gp)
    }
    /// Every rational field of `SepCfg`, with slack `m` on each side.
    fn fields(&self, e: f64, g: f64, k: f64, p0: f64, bu: f64, m: f64) -> Vec<(&'static str, bool)> {
        let (b, t) = (self.b, self.t as f64);
        let gp = g * (1.0 - 1.0 / self.jlo);
        let (dl, sg) = (self.dl(), self.sg());
        let cl = gp - sg;
        let q = self.q(bu);
        let h = ((self.p as u64 + 1) / 2) as f64;
        let le = |x: f64, y: f64| x * (1.0 + m) <= y * (1.0 - m);
        vec![
            ("hβu", 4.0 * self.p * (1.0 + m) <= bu * bu * (self.p + 1.0).powi(2)),
            ("hp₀", p0 <= gp * (1.0 - m)),
            ("lin0", le(b, 4.0 * e * (cl - t * dl))),
            ("lin1", le(b * (1.0 - p0) + 4.0 * e * e * p0, 4.0 * e * (cl - t * dl - p0 + 2.0 * e * p0))),
            ("quad0", le((1.0 + 1.0 / k) * q * q + (1.0 + k) * b * p0 * (1.0 - p0),
                4.0 * e * p0 * (cl - dl - p0) + 4.0 * e * e * p0 * p0)),
            ("quad1", le((1.0 + 1.0 / k) * q * q / gp + (1.0 + k) * b * (1.0 - gp) + 4.0 * e * (sg + dl),
                4.0 * e * e * gp)),
            ("convex", le((1.0 + k) * b, 4.0 * e * (1.0 - e))),
            ("hpar", le(b + 4.0 * e * t * (self.p + 2.0) / self.d() + 8.0 * e * h / self.d(), 4.0 * e * e)),
        ]
    }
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

fn main() {
    let v: Vec<u64> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (p, t, a, l) = (v[0], v[1] as usize, v[2], v[3]);
    let s = (a + l) * (a + l + 1) / 2 + t as u64 * (l * a + l * (l + 1) / 2);
    let jlo = 64 * X0 * (1u64 << a) / (65 * X0 + 64);
    let pf = p as f64;
    let c = Cfg { p: pf, t, jlo: jlo as f64, b: (4.0 * pf / (pf + 1.0).powi(2)).powi(t as i32),
                  beta: 2.0 * pf.sqrt() / (pf + 1.0) };
    let mut best = (f64::INFINITY, 0u64, 0.0, 0.0);
    for gi in 32..20000u64 {
        let g = 1.0 / gi as f64;
        let e = c.eps_min(g) * 1.000001;
        if e > 0.5 { continue; }
        let am = amin(g, e);
        let st = stages(am, g, e);
        if st < best.0 { best = (st, gi, e, am); }
    }
    println!("depth {s}, Jlo {jlo}; float optimum C≈{:.1} at G={} ε={:.6e} A={:.3}",
             best.0 * s as f64, best.1, best.2, best.3);
    let bu = ((c.beta * 1e7).ceil() + 1.0) / 1e7;
    let mut out = Vec::new();
    for gi in best.1.saturating_sub(40)..best.1 + 41 {
        let g = 1.0 / gi as f64;
        let gp = g * (1.0 - 1.0 / c.jlo);
        let kf = (c.q(bu) / gp.sqrt()) / (c.b * (1.0 - gp)).sqrt();
        let k = (kf * 1e4).round() / 1e4;
        let e0 = c.eps_min(g);
        let mut chosen = None;
        'outer: for i in 0..2000 {
            let e = (e0 * (1.0 + i as f64 * 1e-5) * 1e7).ceil() / 1e7;
            for m in [2u64, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 128] {
                let p0 = 1.0 / (gi * m) as f64;
                if c.fields(e, g, k, p0, bu, 1e-9).iter().all(|x| x.1) {
                    chosen = Some((e, m));
                    break 'outer;
                }
            }
        }
        let Some((e, m)) = chosen else { continue };
        let a16 = (amin(g, e) * 16.0).round() as i64;
        for ai in a16 - 24..=a16 + 24 {
            let af = ai as f64 / 16.0;
            let nu = ((nu_f(af, g, e) * (1.0 + 1e-9)) * 1e4).ceil() / 1e4;
            if nu >= 1.0 || 4.5 > nu * af { continue; }
            let lr = (2.0 * af).ln() / (1.0 / nu).ln();
            // best a/b with b ≤ 400, a ≥ L b (with margin)
            let mut br = (u64::MAX, 1u64);
            for bb in 1..=400u64 {
                let aa = (lr * bb as f64 * (1.0 + 1e-12)).ceil() as u64;
                if (aa as f64) * (br.1 as f64) < (br.0 as f64) * (bb as f64) { br = (aa, bb); }
            }
            let cc = ((br.0 as f64 / br.1 as f64) * s as f64 - 1e-9).ceil() as u64;
            out.push((cc, gi, e, k, m, bu, ai, nu, br));
        }
    }
    out.sort_by(|x, y| x.0.cmp(&y.0).then(x.8.1.cmp(&y.8.1)));
    for x in out.iter().take(8) {
        println!("C={} G={} ε={:.7} κ={:.4} p₀=1/({}·{}) βu={:.7} A={}/16 ν={:.4} ratio={}/{}",
                 x.0, x.1, x.2, x.3, x.1, x.4, x.5, x.6, x.7, x.8.0, x.8.1);
    }
}
