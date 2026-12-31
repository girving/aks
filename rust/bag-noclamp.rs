#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
---
//! Checks the no-clamp induction of `docs/bag-placement.md` on the size tables alone, with the
//! below counts `A` defined by the recurrence (as `AKS/Bags/Placement.lean` defines `placeA`),
//! not by simulating registers (`rust/bag-subtree.rs` checks that the recurrence is the truth).
//! For every stage `t ≤ numStages`, every level `l` with `t + l` even and a nonempty level below
//! (`HasKids`), and every `x < 2^l`: `f ≤ A ≤ f + h`, `top ≤ Z ≤ top + h`, `f ≤ s/2`, and the
//! piece bound `0 ≤ A − f_C ≤ h_P`. Also the table facts the proof uses: `l + 3 ≤ k`, `s_P ≤ 3 f_C + 2`,
//! `f_B < f_C ∨ f_C = 0`, and in the case `f_C = 0, h_P = 1` the piece lies above (`a = 0`).
//! Usage: `bag-noclamp.rs kmin kmax` (seiferasParams).

fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (kmin, kmax) = (a.first().copied().unwrap_or(10), a.get(1).copied().unwrap_or(20));
    let (g, av, nu) = (1.0 / 202.0f64, 35.0 / 4.0f64, 182.0 / 625.0f64);
    let gc = g.max(1.0 / (av * av));
    for k in kmin..=kmax {
        let n = (1u64 << k) as f64;
        let cap = |t: usize, l: usize| n * nu.powi(t as i32) * av.powi(l as i32);
        let mut s: Vec<Vec<i64>> = vec![(0..=k).map(|l| if l == 0 { 1i64 << k } else { 0 }).collect()];
        let fr = |t: usize, l: usize, s: i64| -> i64 {
            if l == 0 { 0 } else if k <= l + 1 { s / 2 } else { (g * cap(t, l)).floor().min(1e15) as i64 }
        };
        let mut t = 0;
        // numStages: least t with gc * cap(t, k - 2) < 1
        while gc * cap(t, k - 2) >= 1.0 {
            let st = &s[t];
            let f: Vec<i64> = (0..=k).map(|l| fr(t, l, st[l])).collect();
            let h: Vec<i64> = (0..=k).map(|l| (st[l] / 2 - f[l]).max(0)).collect();
            let spc = |l: usize| st[l] - 2 * h[l];
            let nx: Vec<i64> = (0..=k).map(|l| {
                let ch = if l + 1 <= k { 2 * spc(l + 1) } else { 0 };
                ch + if l == 0 { spc(0) } else { h[l - 1] }
            }).collect();
            s.push(nx);
            t += 1;
        }
        let ns = t;
        let f = |t: usize, l: usize| fr(t, l, s[t][l]);
        let h = |t: usize, l: usize| (s[t][l] / 2 - f(t, l)).max(0);
        let top = |t: usize, l: usize| s[t][l] - f(t, l) - 2 * h(t, l);
        let mm = |t: usize, l: usize| if t == 0 || l + 1 > k { 0 } else { top(t - 1, l + 1) + f(t - 1, l + 1) };
        let kids = |t: usize, l: usize| (l + 1..=k).any(|j| s[t][j] > 0);
        let mut prev: Vec<Vec<i64>> = (0..=k).map(|l| vec![0i64; 1 << l]).collect();
        let (mut checked, mut bad, mut tab_bad, mut deep, mut badcase) = (0usize, 0usize, 0usize, 0usize, 0usize);
        for t in 0..=ns {
            let mut cur: Vec<Vec<i64>> = (0..=k).map(|l| vec![0i64; 1 << l]).collect();
            if t > 0 {
                for l in 0..=k {
                    for x in 0..(1usize << l) {
                        let fc = if l + 1 <= k { f(t - 1, l + 1) } else { 0 };
                        cur[l][x] = if l == 0 { fc } else {
                            prev[l - 1][x / 2] + if x % 2 == 1 { mm(t - 1, l - 1) - h(t - 1, l - 1) } else { 0 }
                                - f(t - 1, l - 1) + fc
                        };
                    }
                }
            }
            for l in 0..=k {
                if (t + l) % 2 != 0 || !kids(t, l) { continue; }
                if l + 3 > k { deep += 1; }
                let (fb, hb, tb, sb) = (f(t, l), h(t, l), top(t, l), s[t][l]);
                if 2 * fb > sb { bad += 1; }
                if l >= 1 {
                    let (fc, sp, hp) = (f(t - 1, l + 1), s[t - 1][l - 1], h(t - 1, l - 1));
                    if sp > 3 * fc + 2 { tab_bad += 1; }
                    if !(fb < fc || fc == 0) { tab_bad += 1; }
                    if fc == 0 && hp == 1 { badcase += 1; }
                }
                for x in 0..(1usize << l) {
                    checked += 1;
                    let av = cur[l][x];
                    let z = sb - av - mm(t, l);
                    let ok = fb <= av && av <= fb + hb && tb <= z && z <= tb + hb;
                    let piece = if l >= 1 { let pa = av - f(t - 1, l + 1); 0 <= pa && pa <= h(t - 1, l - 1) } else { true };
                    let bc = if l >= 1 && f(t - 1, l + 1) == 0 && h(t - 1, l - 1) == 1 { av - f(t - 1, l + 1) == 0 } else { true };
                    if !(ok && piece && bc) {
                        bad += 1;
                        if bad <= 5 { println!("  k={k} t={t} l={l} x={x}: A={av} Z={z} f={fb} h={hb} top={tb} s={sb}"); }
                    }
                }
            }
            prev = cur;
        }
        println!("k={k} numStages={ns}: {checked} (t,l,x) checked, {bad} failures, {tab_bad} table failures, \
                  {deep} with l+3>k, {badcase} (t,l) in the case f_C=0, h_P=1");
    }
}
