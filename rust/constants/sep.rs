//! The damped separator condition `SepCond` of `LPS.SepCfg` (`AKS/Separator/LPSSep.lean`,
//! `AKS/Separator/BlockFit.lean`) for per-round LPS primes `p_t` on at least `Rlo` rows, in
//! floating point and in exact rationals.
#![allow(dead_code)]

use num_rational::BigRational;
use num_traits::{One, Signed};
use super::bag::q;

/// `grp[t]`: round `t` runs on groups of `rows / grp[t]` rows (empty: every round on whole blocks).
pub struct Sep { pub p: Vec<f64>, pub rlo: f64, pub grp: Vec<f64> }

impl Sep {
    pub fn t(&self) -> usize { self.p.len() }
    pub fn b(&self) -> f64 { self.p.iter().map(|&p| 4.0 * p / (p + 1.0).powi(2)).product() }
    pub fn beta(&self, t: usize) -> f64 { 2.0 * self.p[t].sqrt() / (self.p[t] + 1.0) }
    pub fn dl(&self, t: usize) -> f64 {
        (self.p[t] + 2.0) / (2.0 * self.rlo) * self.grp.get(t).copied().unwrap_or(1.0)
    }
    pub fn delta(&self) -> f64 { (0..self.t()).map(|t| self.dl(t)).sum() }
    pub fn dlast(&self) -> f64 { self.dl(self.t() - 1) }
    pub fn sg(&self) -> f64 { 2.0 / self.rlo }
    pub fn q(&self, bu: &[f64]) -> f64 {
        let t = self.t();
        (0..t - 1).map(|k| self.dl(k) * (k + 1..t).map(|s| bu[s]).product::<f64>()).sum()
    }
    /// The least `ε` from the divided `quad1` with the best `κ`, at `γ' = γ (1 − 1/Rlo)`.
    pub fn eps_min(&self, g: f64, bu: &[f64]) -> f64 {
        let gp = g * (1.0 - 1.0 / self.rlo);
        let a = (self.q(bu) / gp.sqrt() + (self.b() * (1.0 - gp)).sqrt()).powi(2);
        let l = 4.0 * (self.sg() + self.dlast());
        (l + (l * l + 16.0 * gp * a).sqrt()) / (8.0 * gp)
    }
    /// The best `κ` for `quad1`.
    pub fn kappa(&self, g: f64, bu: &[f64]) -> f64 {
        let gp = g * (1.0 - 1.0 / self.rlo);
        (self.q(bu) / gp.sqrt()) / (self.b() * (1.0 - gp)).sqrt()
    }
    /// Every condition of `SepCond` with slack `m` on each side (floats).
    pub fn ok(&self, e: f64, g: f64, k: f64, p0: f64, bu: &[f64], m: f64) -> bool {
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

/// The fields of `SepCond` (and `hβu2`) violated, exactly: primes `p`, rows `rlo`, `γ = g`.
pub fn check_exact(p: &[u64], rlo: u64, e: &BigRational, g: &BigRational, k: &BigRational,
                   p0: &BigRational, bu: &[BigRational]) -> Vec<&'static str> {
    let one = BigRational::one();
    let (two, four) = (q(2, 1), q(4, 1));
    let t = p.len();
    let pr = |i: usize| q(p[i] as i64, 1);
    let r = q(rlo as i64, 1);
    let b: BigRational = (0..t).fold(one.clone(), |acc, i| {
        let d = pr(i) + &one;
        acc * (&four * pr(i) / (&d * &d))
    });
    let dl = |i: usize| (pr(i) + &two) / (&two * &r);
    let delta: BigRational = (0..t).fold(q(0, 1), |acc, i| acc + dl(i));
    let dlast = dl(t - 1);
    let qq: BigRational = (0..t - 1).fold(q(0, 1), |acc, kk| {
        acc + dl(kk) * (kk + 1..t).fold(one.clone(), |a2, s| a2 * &bu[s])
    });
    let gp = g * (&one - &one / &r);
    let sg = &two / &r;
    let c = &gp - &sg - &delta;
    let kk = &one + &one / k;
    let mut bad = Vec::new();
    let mut need = |name, ok: bool| if !ok { bad.push(name) };
    need("hβu2", (0..t).all(|i| {
        let d = pr(i) + &one;
        &four * pr(i) <= &bu[i] * &bu[i] * &d * &d && !bu[i].is_negative()
    }));
    need("hκ", k.is_positive());
    need("hp₀", p0.is_positive());
    need("hp₀γ", *p0 <= gp);
    need("hτ", c.is_positive());
    need("lin0", b <= &four * e * &c);
    need("lin1", &b * (&one - p0) + &four * e * e * p0 <= &four * e * (&c - p0 + &two * e * p0));
    need("quad0", &kk * &qq * &qq + (&one + k) * &b * (p0 * (&one - p0))
        <= &four * e * p0 * (&gp - &sg - &dlast - p0) + &four * e * e * p0 * p0);
    need("quad1", &kk * &qq * &qq / &gp + (&one + k) * &b * (&one - &gp) + &four * e * (&sg + &dlast)
        <= &four * e * e * &gp);
    need("convex", (&one + k) * &b <= &four * e * (&one - e));
    bad
}
