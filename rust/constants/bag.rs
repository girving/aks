//! The bag-tree constraints of `Params` (`AKS/Bags/Params.lean`), in floating point for searches
//! and in exact rationals (`check_exact`, `ratio_exact`) to confirm candidates before Lean does.
#![allow(dead_code)]

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// Lower bounds on `ν` from each constraint, at `(A, γ, ε)`; `None` if `(2εA)² ≥ 1`.
pub fn nu_terms(a: f64, g: f64, e: f64) -> Option<[(&'static str, f64); 4]> {
    let x = 2.0 * e * a;
    if x * x >= 1.0 { return None; }
    Some([
        ("hC3", 4.0 * g * a + 0.5 / a + 1.0 / (2.0 * a - 1.0)),
        ("hC4_gt1", 2.0 * a * e + 1.0 / a),
        // `4 γc ≤ ν (ν - 1/(2A))`, as a lower bound on `ν`
        ("hleaf", { let c = 4.0 * g.max(1.0 / (a * a)); let h = 0.25 / a; h + (h * h + c).sqrt() }),
        ("hC4_eq1", (2.0 * g * e * a + e * g / a + e / (2.0 * a) + 2.0 * g * e * a / (1.0 - x * x)
            + 2.0 / (8.0 * a * a * a - 2.0 * a) + g / a) / g),
    ])
}

/// The least `ν` the constraints allow (`2` if none).
pub fn nu_min(a: f64, g: f64, e: f64) -> f64 {
    match nu_terms(a, g, e) {
        Some(t) => t.iter().map(|x| x.1).fold(0.0, f64::max),
        None => 2.0,
    }
}

/// Stages per level `ln(2A) / ln(1/ν)` at the least `ν`.
pub fn stages(a: f64, g: f64, e: f64) -> f64 {
    let nu = nu_min(a, g, e);
    if nu < 1.0 { (2.0 * a).ln() / (1.0 / nu).ln() } else { f64::INFINITY }
}

/// The best `A` (golden section on `[3, 100]`).
pub fn best_a(g: f64, e: f64) -> f64 {
    let (mut lo, mut hi) = (3.0f64, 100.0f64);
    for _ in 0..80 {
        let m1 = lo + (hi - lo) * 0.381966;
        let m2 = lo + (hi - lo) * 0.618034;
        if stages(m1, g, e) <= stages(m2, g, e) { hi = m2 } else { lo = m1 }
    }
    (lo + hi) / 2.0
}

pub fn q(n: i64, d: i64) -> BigRational { BigRational::new(n.into(), d.into()) }

/// Exact rational from a float, rounded up on a grid of `1/den`.
pub fn ceil_q(x: f64, den: i64) -> BigRational { q((x * den as f64).ceil() as i64, den) }

/// The `Params` constraints violated by `(γ, ε, ν, A)`, exactly.
pub fn check_exact(g: &BigRational, e: &BigRational, nu: &BigRational, a: &BigRational) -> Vec<&'static str> {
    let one = BigRational::one();
    let two = q(2, 1);
    let x = &two * e * a;
    let x2 = &x * &x;
    let mut bad = Vec::new();
    let mut need = |name, ok: bool| if !ok { bad.push(name) };
    need("hγ_pos", g.is_positive());
    need("hγ_half", *g <= q(1, 2));
    need("hε", e.is_positive() && *e < one);
    need("hA", *a > one);
    need("hν", nu.is_positive() && *nu < one);
    need("h2εA", x2 < one);
    need("hC3", *nu >= q(4, 1) * g * a + &one / (&two * a) + &one / (&two * a - &one));
    need("hC4_gt1", &two * a * e + &one / a <= *nu);
    let a3 = a * a * a;
    let inv = &one / (q(8, 1) * &a3 - &two * a);
    if x2 < one {
        let lhs = &two * g * e * a + e * g / a + e / (&two * a)
            + &two * g * e * a / (&one - &x2) + &inv + g / a + &inv;
        need("hC4_eq1", lhs <= g * nu);
    }
    need("hC_bound", q(6, 1) * a / (q(4, 1) + &two * g) <= q(1024, 1));
    let gc = if *g >= &one / (a * a) { g.clone() } else { &one / (a * a) };
    need("hleaf", q(4, 1) * gc <= nu * (nu - &one / (&two * a)));
    bad
}

/// Does `ν^sa (2A)^sb ≤ 1` hold (`hsf`)? In integers: `n^sa x^sb ≤ d^sa y^sb`.
pub fn hsf(nu: &BigRational, a: &BigRational, sa: u64, sb: u64) -> bool {
    let ta = q(2, 1) * a;
    let (n, d) = (nu.numer(), nu.denom());
    let (x, y) = (ta.numer(), ta.denom());
    n.pow(sa as u32) * x.pow(sb as u32) <= d.pow(sa as u32) * y.pow(sb as u32)
}

/// The least ratio `sa/sb` with `sb ≤ bmax` and `hsf`, exactly (floats propose, rationals check).
pub fn ratio_exact(nu: &BigRational, a: &BigRational, bmax: u64) -> (u64, u64) {
    let f = |r: &BigRational| r.numer().to_string().parse::<f64>().unwrap()
        / r.denom().to_string().parse::<f64>().unwrap();
    let l = (2.0 * f(a)).ln() / (1.0 / f(nu)).ln();
    let mut best = (u64::MAX, 1u64);
    for b in 1..=bmax {
        let mut s = (l * b as f64 * (1.0 - 1e-12)).ceil() as u64;
        // only candidates that would improve on the best need the exact check
        if (s as u128) * (best.1 as u128) >= (best.0 as u128) * (b as u128) { continue; }
        while !hsf(nu, a, s, b) { s += 1; }
        if (s as u128) * (best.1 as u128) < (best.0 as u128) * (b as u128) { best = (s, b); }
    }
    best
}

/// `⌈x⌉` for a nonnegative rational.
pub fn ceil_int(x: &BigRational) -> BigInt {
    let (n, d) = (x.numer(), x.denom());
    let r = n / d;
    if (&r * d) == *n { r } else { r + 1 }
}

pub fn is_zero(x: &BigRational) -> bool { x.is_zero() }
