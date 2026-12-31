#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
---
//! Register sets of the bag tree (`AKS/Bags/Network.lean`: `split`, `stageRegs`, `fringe`).
//! Registers never move; a bag is a set of registers, split by sorted position. Measures, per
//! stage, how many maximal intervals the sets have and whether same-level bags are translates
//! of one another (`regs(l, x) = x·2^(k-l) + regs(l, 0)`), which decides whether a wire's bag
//! and rank can be computed in polylog time.
//! Usage: `bag-regs.rs k [G A_num A_den nu_num nu_den]`, defaults to `seiferasParams`.
use std::collections::HashSet;

fn main() {
    let a: Vec<f64> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let k = a.first().copied().unwrap_or(14.0) as usize;
    let (g, av, nu) = if a.len() >= 6 { (1.0 / a[1], a[2] / a[3], a[4] / a[5]) }
                      else { (1.0 / 202.0, 35.0 / 4.0, 182.0 / 625.0) };
    let gc = g.max(1.0 / (av * av));
    let n = 1usize << k;
    // regs[l][x]: sorted registers of bag (l, x)
    let mut regs: Vec<Vec<Vec<u32>>> = (0..=k).map(|l| vec![Vec::new(); 1 << l]).collect();
    regs[0][0] = (0..n as u32).collect();
    let cap = |t: usize, l: usize| (n as f64) * nu.powi(t as i32) * av.powi(l as i32);
    let mut t = 0;
    loop {
        // stage t: split every bag
        let mut next: Vec<Vec<Vec<u32>>> = (0..=k).map(|l| vec![Vec::new(); 1 << l]).collect();
        for l in 0..=k {
            for x in 0..(1usize << l) {
                let r = &regs[l][x];
                let s = r.len();
                let f = if l == 0 { 0 } else if k <= l + 1 { s / 2 } else { (g * cap(t, l)).floor() as usize };
                let h = (s / 2).saturating_sub(f);
                for (j, &w) in r.iter().enumerate() {
                    if j < f || f + 2 * h <= j {
                        if l == 0 { next[0][0].push(w) } else { next[l - 1][x / 2].push(w) }
                    } else if j < f + h { next[l + 1][2 * x].push(w) } else { next[l + 1][2 * x + 1].push(w) }
                }
            }
        }
        for row in next.iter_mut() { for b in row.iter_mut() { b.sort_unstable(); } }
        regs = next;
        t += 1;
        // metrics
        let mut maxiv = 0; let mut totiv = 0; let mut outside = 0usize; let mut levels_bad = 0;
        let mut worst = (0, 0);
        for l in 0..=k {
            let blk = (n >> l) as u32;
            let mut pats: HashSet<Vec<u32>> = HashSet::new();
            for x in 0..(1usize << l) {
                let r = &regs[l][x];
                let iv = r.windows(2).filter(|w| w[1] != w[0] + 1).count() + usize::from(!r.is_empty());
                if iv > maxiv { maxiv = iv; worst = (l, x); }
                totiv += iv;
                let lo = x as u32 * blk;
                outside += r.iter().filter(|&&w| w < lo || w >= lo + blk).count();
                pats.insert(r.iter().map(|&w| w.wrapping_sub(lo)).collect());
            }
            if pats.len() > 1 {
                levels_bad += 1;
                if std::env::var("DETAIL").is_ok() {
                    // which x disagree with x = 0, and how the patterns differ
                    let base: Vec<u32> = regs[l][0].clone();
                    let mut diff: Vec<usize> = Vec::new();
                    for x in 0..(1usize << l) {
                        let lo = x as u32 * blk;
                        let pat: Vec<u32> = regs[l][x].iter().map(|&w| w.wrapping_sub(lo)).collect();
                        if pat != base { diff.push(x); }
                    }
                    let show: Vec<String> = diff.iter().take(6).map(|&x| {
                        let lo = x as u32 * blk; let r = &regs[l][x];
                        format!("x={x} size={} vs {} ivs={:?}", r.len(), base.len(), ivs(r, lo))
                    }).collect();
                    println!("    level {l}: {} patterns, {} of {} bags differ from x=0 (base ivs {:?}); {}",
                             pats.len(), diff.len(), 1usize << l, ivs(&base, 0), show.join("; "));
                }
            }
        }
        println!("t={t:3} max_intervals={maxiv:6} (bag l={} x={}) total_intervals={totiv:8} outside_native_block={outside:8} levels_not_translates={levels_bad}",
                 worst.0, worst.1);
        // Additivity: intervals of (l, x) relative to x's block are base + Σ_j bit_j(x) δ_j.
        let mut add_fail = 0usize; let mut count_fail = 0usize; let mut checked = 0usize;
        for l in 1..=k {
            let blk = (n >> l) as i64;
            let iv: Vec<Vec<(i64, i64)>> = (0..(1usize << l)).map(|x| ivs(&regs[l][x], (x as i64 * blk) as u32)).collect();
            let base = &iv[0];
            for x in 0..(1usize << l) {
                if iv[x].len() != base.len() { count_fail += 1; continue; }
                for (i, &(a, b)) in iv[x].iter().enumerate() {
                    let mut pa = base[i].0; let mut pb = base[i].1;
                    for j in 0..l { if x >> j & 1 == 1 {
                        let d = &iv[1 << j];
                        if d.len() != base.len() { pa = i64::MIN; break; }
                        pa += d[i].0 - base[i].0; pb += d[i].1 - base[i].1;
                    } }
                    checked += 1;
                    if pa != a || pb != b { add_fail += 1; }
                }
            }
        }
        println!("    additivity: {checked} intervals checked, {add_fail} fail, {count_fail} bags with a different interval count");
        if gc * cap(t, k - 2) < 1.0 || t > 400 { break; }
    }
}

/// Maximal intervals of `r`, shifted by `-lo` (as signed, so registers below `lo` show as negative).
fn ivs(r: &[u32], lo: u32) -> Vec<(i64, i64)> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < r.len() {
        let mut j = i;
        while j + 1 < r.len() && r[j + 1] == r[j] + 1 { j += 1; }
        v.push((r[i] as i64 - lo as i64, r[j] as i64 - lo as i64));
        i = j + 1;
    }
    v
}
