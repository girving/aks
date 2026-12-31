#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
---
//! Diagnostics for a sharper capacity invariant (`rust/bag-sizes.rs`): at each step where a bag
//! at level `l` receives odd kicks from its children, how full was its parent, and what slack
//! is left against `(4γA + 1/(2A)) cap`?
//! Usage: `rust/bag-odd.rs G A ν [kmin kmax]`.

fn sp(s: u128, f: u128) -> u128 { s - 2 * (s / 2).saturating_sub(f) }
fn sc(s: u128, f: u128) -> u128 { (s / 2).saturating_sub(f) }

fn main() {
    let v: Vec<f64> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (g, a, nu) = (1.0 / v[0], v[1], v[2]);
    let (kmin, kmax) = (*v.get(3).unwrap_or(&10.0) as usize, *v.get(4).unwrap_or(&40.0) as usize);
    // histograms keyed by (odd kicks?, regime)
    let mut min_par_room_odd = f64::INFINITY; // cap_p - s_p when children are odd (cap ≥ A)
    let mut min_par_room_all = f64::INFINITY;
    let mut worst_excess = f64::NEG_INFINITY; // s' - (4γA + 1/(2A)) cap, cap ≥ A
    let mut worst_excess_odd = f64::NEG_INFINITY;
    let mut n_odd = 0u64; let mut n_all = 0u64;
    let mut fp_gt = 0u64; // children whose fringe exceeds half their count (P = s)
    for k in kmin..=kmax {
        let gc = g.max(1.0 / (a * a));
        let cap = |t: usize, l: usize| (k as f64).exp2() * nu.powi(t as i32) * a.powi(l as i32);
        let mut sz = vec![0u128; k + 2];
        sz[0] = 1u128 << k;
        let mut t = 0;
        while gc * cap(t, k - 2) >= 1.0 {
            let f: Vec<u128> = (0..=k + 1).map(|l| {
                if l == 0 { 0 } else if k <= l + 1 { sz[l] / 2 } else { (g * cap(t, l)).floor() as u128 }
            }).collect();
            let mut nz = vec![0u128; k + 2];
            for l in 0..=k {
                let fc = if l + 1 <= k { 2 * sp(sz[l + 1], f[l + 1]) } else { 0 };
                let fpar = if l == 0 { sp(sz[0], f[0]) } else { sc(sz[l - 1], f[l - 1]) };
                nz[l] = fc + fpar;
                let c = cap(t, l);
                // interior levels with nonempty children, large cap
                if l >= 1 && l + 2 < k && c >= a && (sz[l + 1] > 0 || sz[l - 1] > 0) {
                    n_all += 1;
                    let odd = sz[l + 1] % 2 == 1 && f[l + 1] <= sz[l + 1] / 2;
                    if f[l + 1] > sz[l + 1] / 2 { fp_gt += 1; }
                    let room = cap(t, l - 1) - sz[l - 1] as f64;
                    let ex = nz[l] as f64 - (4.0 * g * a + 0.5 / a) * c;
                    min_par_room_all = min_par_room_all.min(room);
                    worst_excess = worst_excess.max(ex);
                    if odd {
                        n_odd += 1;
                        min_par_room_odd = min_par_room_odd.min(room);
                        worst_excess_odd = worst_excess_odd.max(ex);
                    }
                }
            }
            sz = nz;
            t += 1;
        }
    }
    println!("γ=1/{} A={} ν={}: {} interior large-cap steps, {} with odd kicks, {} with P = s",
        v[0], a, nu, n_all, n_odd, fp_gt);
    println!("  parent room cap_p − s_p: min {:.3} overall, {:.3} when kicks are odd",
        min_par_room_all, min_par_room_odd);
    println!("  excess s' − (4γA + 1/(2A))·cap: max {:.3} overall, {:.3} when odd", worst_excess, worst_excess_odd);
}
