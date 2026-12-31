#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2021"
[profile.dev]
opt-level = 3
---
//! Depth-constant search for block separators whose LPS degree may change from round to round
//! (same blocks: one `q`, a different prime `p_t` per round). Model, in fraction-of-block units:
//!
//! - `R = 2^r` rows per block; round `t` has degree `D_t = p_t + 1 ≤ 2^l_t`, runs of `2^(r - l_t)`,
//!   merge depth `l_t (r - l_t) + l_t (l_t + 1) / 2`; one initial sort of depth `r (r + 1) / 2`.
//! - ℓ2 deviation `q = Π β_t √(γ(1−γ)) + Σ_{t<T} δ_t Π_{s>t} β_s` (rounding has mean zero, so later
//!   rounds damp it), `δ_t = (D_t + 1) / (2R)`, `β_t = 2√p_t / (p_t + 1)`.
//! - Condition `q² + 4εγ(δ_T + 3/R) ≤ 4ε²γ²`: the last round's rounding, one row of threshold
//!   rounding and one pad row stay linear. So `ε ≥ (L + √(L² + q²)) / (2γ)`.
//! - Bag tree: least ν over the `Params` constraints, stages per level `ln(2A) / ln(1/ν)`.
//!
//! Usage: `rust/search-rounds.rs [max_depth]`.

fn is_prime(n: u64) -> bool {
    if n < 2 { return false; }
    let mut d = 2;
    while d * d <= n { if n % d == 0 { return false; } d += 1; }
    true
}

/// Largest prime `p ≡ 1 (mod 4)` with `p + 1 ≤ 2^l`.
fn prime_for(l: u32) -> u64 {
    let mut p = (1u64 << l) - 1;
    while !(p % 4 == 1 && is_prime(p)) { p -= 1; }
    p
}

fn stages(g: f64, e: f64, a: f64) -> f64 {
    let x = 2.0 * e * a;
    if x * x >= 1.0 || e > 0.5 { return f64::INFINITY; }
    let nu = (4.0 * g * a + 2.5 / a)
        .max(2.0 * a * e + 1.0 / a)
        .max(4.5 / a)
        .max((2.0 * g * e * a + e * g / a + e / (2.0 * a) + 2.0 * g * e * a / (1.0 - x * x)
            + 2.0 / (8.0 * a * a * a - 2.0 * a) + g / a) / g);
    if nu >= 1.0 { f64::INFINITY } else { (2.0 * a).ln() / (1.0 / nu).ln() }
}

const NG: usize = 800;
const NE: usize = 1200;
const RG: f64 = 0.99;

struct Table { g: Vec<f64>, pm: Vec<f64> }

impl Table {
    /// `pm[i * NE + k]` = best stages over `A` and over all `ε ≥ E[k]` at `γ = G[i]`.
    fn new() -> Table {
        let g: Vec<f64> = (1..=NG).map(|i| 0.5 * RG.powi(i as i32)).collect();
        let e: Vec<f64> = (0..NE).map(|k| 0.5 * RG.powi(k as i32)).collect();
        let mut pm = vec![f64::INFINITY; NG * NE];
        for i in 0..NG {
            let mut run = f64::INFINITY;
            for k in 0..NE {
                let mut b = f64::INFINITY;
                for a8 in 24..800 { b = b.min(stages(g[i], e[k], a8 as f64 / 8.0)); }
                run = run.min(b);
                pm[i * NE + k] = run;
            }
        }
        Table { g, pm }
    }

    fn best(&self, r: u32, ls: &[u32], ps: &[u64]) -> f64 {
        let rr = (r as f64).exp2();
        let beta: Vec<f64> = ps.iter().map(|&p| 2.0 * (p as f64).sqrt() / (p as f64 + 1.0)).collect();
        let dl: Vec<f64> = ps.iter().map(|&p| (p as f64 + 2.0) / (2.0 * rr)).collect();
        let t = ls.len();
        let mut damp = 0.0;
        for s in 0..t - 1 { damp += dl[s] * beta[s + 1..].iter().product::<f64>(); }
        let prod: f64 = beta.iter().product();
        let l = dl[t - 1] + 3.0 / rr;
        let mut best = f64::INFINITY;
        for i in 0..NG {
            let g = self.g[i];
            let q = prod * (g * (1.0 - g)).sqrt() + damp;
            let emin = (l + (l * l + q * q).sqrt()) / (2.0 * g);
            if emin > 0.5 { continue; }
            let k = ((emin / 0.5).ln() / RG.ln()).floor() as usize;
            best = best.min(self.pm[i * NE + k.min(NE - 1)]);
        }
        best
    }
}

fn cost(r: u32, ls: &[u32]) -> u32 {
    r * (r + 1) / 2 + ls.iter().map(|&l| l * (r - l) + l * (l + 1) / 2).sum::<u32>()
}

fn main() {
    let max_depth: u32 = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(1300);
    let primes: Vec<u64> = (0..=30).map(|l| if l >= 3 { prime_for(l) } else { 0 }).collect();
    let t0 = std::time::Instant::now();
    let tab = Table::new();
    eprintln!("table: {:.1}s", t0.elapsed().as_secs_f64());
    let mut res: Vec<(f64, u32, u32, Vec<u32>)> = Vec::new();
    let mut count = 0u64;
    fn rec(r: u32, ls: &mut Vec<u32>, lmax: u32, md: u32, tab: &Table, primes: &[u64],
           res: &mut Vec<(f64, u32, u32, Vec<u32>)>, count: &mut u64) {
        let s = cost(r, ls);
        if s > md { return; }
        if !ls.is_empty() {
            *count += 1;
            let ps: Vec<u64> = ls.iter().map(|&l| primes[l as usize]).collect();
            let v = tab.best(r, ls, &ps);
            if v.is_finite() { res.push((v * s as f64, s, r, ls.clone())); }
        }
        if ls.len() < 8 {
            for l in 3..=lmax { ls.push(l); rec(r, ls, l, md, tab, primes, res, count); ls.pop(); }
        }
    }
    for r in 16..=32 {
        let mut ls = Vec::new();
        rec(r, &mut ls, r.min(28), max_depth, &tab, &primes, &mut res, &mut count);
    }
    eprintln!("{} sequences in {:.1}s", count, t0.elapsed().as_secs_f64());
    res.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    for x in res.iter().take(15) {
        let ps: Vec<u64> = x.3.iter().map(|&l| primes[l as usize]).collect();
        println!("C≈{:.0}  S={}  r={}  l={:?}  p={:?}", x.0, x.1, x.2, x.3, ps);
    }
    if let Some(x) = res.iter().find(|x| x.3.iter().all(|&l| l == x.3[0])) {
        println!("best with one degree: C≈{:.0}  S={}  r={}  l={:?}", x.0, x.1, x.2, x.3);
    }
}
