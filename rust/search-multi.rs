#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
---
//! Block separators whose LPS degree changes from round to round, on `R` rows (any integer, not
//! a multiple of the degrees). Round `t` has degree `D_t = p_t + 1 ≤ 2^l_t` and runs of length
//! `⌈R / D_t⌉ ≤ 2^(c - l_t)`, merged in depth `l_t (c - l_t) + l_t (l_t + 1) / 2`; the first sort
//! has depth `c (c + 1) / 2` for `R ≤ 2^c`. So `R ≤ Rhi = min(2^c, min_t D_t 2^(c - l_t))`, and
//! fitting every size leaves `R ≥ Rlo = 64 X₀ Rhi / (65 X₀ + 64)`.
//!
//! Damped condition at `Rlo`: `γ' = γ (1 - 1/Rlo)`, `σ = 2/Rlo`, `δ_t = (D_t + 1)/(2 Rlo)`,
//! `B = Π β_t²`, `Q = Σ_{t < T-1} δ_t Π_{s > t} β_s`, least `ε` from `quad1` with the best `κ`.
//! Usage: `rust/search-multi.rs [max_depth] [max_rounds]`.

const X0: f64 = 2483.0;

fn is_prime(n: u64) -> bool {
    if n < 2 { return false; }
    let mut d = 2;
    while d * d <= n { if n % d == 0 { return false; } d += 1; }
    true
}

fn prime_for(l: u32) -> u64 {
    let mut p = (1u64 << l) - 1;
    while !(p % 4 == 1 && is_prime(p)) { p -= 1; }
    p
}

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
    for _ in 0..60 {
        let m1 = lo + (hi - lo) * 0.381966;
        let m2 = lo + (hi - lo) * 0.618034;
        if stages(m1, g, e) <= stages(m2, g, e) { hi = m2 } else { lo = m1 }
    }
    (lo + hi) / 2.0
}

const NG: usize = 400;
const NE: usize = 900;
const RG: f64 = 0.985;

/// `pm[i * NE + k]`: least stages per level over `A` and over `ε ≥ E[k]`, at `γ = G[i]`.
struct Table { g: Vec<f64>, pm: Vec<f64> }

impl Table {
    fn new() -> Table {
        let g: Vec<f64> = (1..=NG).map(|i| 0.5 * RG.powi(i as i32)).collect();
        let es: Vec<f64> = (0..NE).map(|k| 0.5 * RG.powi(k as i32)).collect();
        let rows: Vec<Vec<f64>> = std::thread::scope(|sc| {
            let hs: Vec<_> = (0..NG).map(|i| { let (gi, es) = (g[i], &es); sc.spawn(move || {
                let mut run = f64::INFINITY;
                es.iter().map(|&e| { run = run.min(stages(amin(gi, e), gi, e)); run }).collect::<Vec<_>>()
            })}).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        Table { g, pm: rows.concat() }
    }
}

/// Best stages per level over the `γ` grid, for this sequence of primes on `Rlo` rows.
fn best_stages(tab: &Table, ps: &[u64], rlo: f64) -> (f64, f64, f64) {
    let t = ps.len();
    let beta: Vec<f64> = ps.iter().map(|&p| 2.0 * (p as f64).sqrt() / (p as f64 + 1.0)).collect();
    let dl: Vec<f64> = ps.iter().map(|&p| (p as f64 + 2.0) / (2.0 * rlo)).collect();
    let b: f64 = beta.iter().map(|x| x * x).product();
    let mut q = 0.0;
    for s in 0..t - 1 { q += dl[s] * beta[s + 1..].iter().product::<f64>(); }
    let l = 4.0 * (2.0 / rlo + dl[t - 1]);
    let mut best = (f64::INFINITY, 0.0, 0.0);
    for i in 0..NG {
        let g = tab.g[i];
        let gp = g * (1.0 - 1.0 / rlo);
        let a = (q / gp.sqrt() + (b * (1.0 - gp)).sqrt()).powi(2);
        let e = (l + (l * l + 16.0 * gp * a).sqrt()) / (8.0 * gp);
        if e > 0.5 { continue; }
        let k = ((e / 0.5).ln() / RG.ln()).floor() as usize;
        let v = tab.pm[i * NE + k.min(NE - 1)];
        if v < best.0 { best = (v, 1.0 / g, e); }
    }
    best
}

fn main() {
    let args: Vec<u32> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let md = *args.first().unwrap_or(&1100);
    let mt = *args.get(1).unwrap_or(&6) as usize;
    let primes: Vec<u64> = (0..=30).map(|l| if l >= 3 { prime_for(l) } else { 0 }).collect();
    let t0 = std::time::Instant::now();
    let tab = Table::new();
    eprintln!("table {:.1}s", t0.elapsed().as_secs_f64());
    let mut res: Vec<(f64, u32, u32, Vec<u32>, f64, f64, f64)> = Vec::new();
    let mut count = 0u64;
    for c in 14..=30u32 {
        let base = c * (c + 1) / 2;
        let mut stack: Vec<Vec<u32>> = vec![vec![]];
        while let Some(ls) = stack.pop() {
            let s = base + ls.iter().map(|&l| l * (c - l) + l * (l + 1) / 2).sum::<u32>();
            if s > md { continue; }
            if !ls.is_empty() {
                count += 1;
                let ps: Vec<u64> = ls.iter().map(|&l| primes[l as usize]).collect();
                let rhi = ls.iter().zip(&ps)
                    .map(|(&l, &p)| (p + 1) as f64 * ((c - l) as f64).exp2())
                    .fold((c as f64).exp2(), f64::min);
                let rlo = (64.0 * X0 * rhi / (65.0 * X0 + 64.0)).floor();
                let (st, g, e) = best_stages(&tab, &ps, rlo);
                if st.is_finite() { res.push((st * s as f64, s, c, ls.clone(), g, e, rlo)); }
            }
            if ls.len() < mt {
                for l in 3..c { let mut n = ls.clone(); n.push(l); stack.push(n); }
            }
        }
    }
    eprintln!("{count} sequences in {:.1}s", t0.elapsed().as_secs_f64());
    res.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    for x in res.iter().take(15) {
        let ps: Vec<u64> = x.3.iter().map(|&l| primes[l as usize]).collect();
        println!("C≈{:.0} S={} c={} l={:?} p={:?} G={} ε={:.3e} Rlo={}", x.0, x.1, x.2, x.3, ps, x.4, x.5, x.6);
    }
    if let Some(x) = res.iter().find(|x| x.3.iter().all(|&l| l == x.3[0])) {
        println!("best with one degree: C≈{:.0} S={} c={} l={:?}", x.0, x.1, x.2, x.3);
    }
}
