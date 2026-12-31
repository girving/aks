#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
---
//! Tests whether the bag tree's register sets are nested intervals (`AKS/Bags/Network.lean`:
//! `split`, `stageRegs`, `fringe`): at every stage, the registers of the subtree under each bag
//! (l, x) form one interval `I(l, x)`, the left child's interval lies below the right child's, and
//! `I(l + 1, 2x + b) = I(l, x).lo + off(t, l, b)` depends on x only through `I(l, x)`. If so a
//! wire's bag and rank follow by descending the tree with polylog arithmetic.
//! Usage: `bag-subtree.rs k [G A_num A_den nu_num nu_den]`, defaults to `seiferasParams`.

fn main() {
    let a: Vec<f64> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let k = a.first().copied().unwrap_or(14.0) as usize;
    let (g, av, nu) = if a.len() >= 6 { (1.0 / a[1], a[2] / a[3], a[4] / a[5]) }
                      else { (1.0 / 202.0, 35.0 / 4.0, 182.0 / 625.0) };
    let gc = g.max(1.0 / (av * av));
    let n = 1usize << k;
    let mut regs: Vec<Vec<Vec<u32>>> = (0..=k).map(|l| vec![Vec::new(); 1 << l]).collect();
    regs[0][0] = (0..n as u32).collect();
    let cap = |t: usize, l: usize| (n as f64) * nu.powi(t as i32) * av.powi(l as i32);
    let mut t = 0;
    let (mut noncontig, mut order_bad, mut odd) = (0usize, 0usize, 0usize);
    let mut prev_a: Vec<Vec<i64>> = Vec::new();
    let mut prev_z: Vec<Vec<i64>> = Vec::new();
    let (mut clamp_p, mut clamp_c) = (0usize, 0usize);
    let mut marg = [f64::MAX; 4];
    let mut tight = 0usize;
    let mut pkids: Vec<Vec<bool>> = Vec::new();
    // per stage t: size of bags at each level (0 if empty), and the split's f, h, top
    let mut sz_t: Vec<Vec<i64>> = Vec::new();
    let mut f_t: Vec<Vec<i64>> = Vec::new();
    let mut h_t: Vec<Vec<i64>> = Vec::new();
    let mut top_t: Vec<Vec<i64>> = Vec::new();
    let (mut orc_ok, mut orc_bad) = (0usize, 0usize);
    // crude imbalance bound per (stage, level), and the worst ratios seen
    let mut crude_t: Vec<Vec<i64>> = Vec::new();
    let mut len_t: Vec<Vec<i64>> = Vec::new();
    let mut chain = vec![(0i64, 0i64, 0i64); 41];
    let mut addby = vec![(0i64, 0i64, 0i64); 41];
    let (mut worst_d, mut worst_c, mut crude_bad) = (0.0f64, 0.0f64, 0usize);
    let (mut worst_c40, mut shown) = (0.0f64, 0usize);
    let (mut worst_delta, mut worst_scap) = (0.0f64, 0.0f64);
    let mut dby = vec![(0i64, 0usize); 41];
    let mut prev_m: Vec<Vec<i64>> = Vec::new();
    let (mut rec_ok, mut rec_bad) = (0usize, 0usize);
    loop {
        let mut fl: Vec<i64> = vec![0; k + 1];
        let mut hl: Vec<Vec<i64>> = (0..=k).map(|l| vec![0; 1 << l]).collect();
        let mut topl: Vec<Vec<i64>> = (0..=k).map(|l| vec![0; 1 << l]).collect();
        let mut next: Vec<Vec<Vec<u32>>> = (0..=k).map(|l| vec![Vec::new(); 1 << l]).collect();
        for l in 0..=k {
            for x in 0..(1usize << l) {
                let r = &regs[l][x];
                let s = r.len();
                if s % 2 == 1 { odd += 1; }
                let f = if l == 0 { 0 } else if k <= l + 1 { s / 2 } else { (g * cap(t, l)).floor() as usize };
                let h = (s / 2).saturating_sub(f);
                fl[l] = f.min(1usize << 40) as i64; hl[l][x] = h as i64; topl[l][x] = s as i64 - f as i64 - 2 * h as i64;
                for (j, &w) in r.iter().enumerate() {
                    if j < f || f + 2 * h <= j {
                        if l == 0 { next[0][0].push(w) } else { next[l - 1][x / 2].push(w) }
                    } else if j < f + h { next[l + 1][2 * x].push(w) } else { next[l + 1][2 * x + 1].push(w) }
                }
            }
        }
        sz_t.push((0..=k).map(|l| regs[l][0].len() as i64).collect());
        for l in 0..=k { let c = cap(t, l); if regs[l][0].len() > 0 && c >= 20.0 { let r = regs[l][0].len() as f64 / c; if r > worst_scap { worst_scap = r; } } }
        f_t.push(fl.clone());
        h_t.push((0..=k).map(|l| hl[l][0]).collect());
        top_t.push((0..=k).map(|l| topl[l][0]).collect());
        for l in 0..=k { for x in 0..(1usize << l) { if regs[l][x].len() != regs[l][0].len() { odd += 1000000; } } }
        for row in next.iter_mut() { for b in row.iter_mut() { b.sort_unstable(); } }
        regs = next;
        t += 1;
        if std::env::var("SHOW").is_ok() && t <= 8 {
            println!("== after stage {t}");
            for l in 0..=k {
                let row: Vec<String> = (0..(1usize << l).min(4)).filter(|&x| !regs[l][x].is_empty()).map(|x| {
                    let r = &regs[l][x];
                    let mut v = Vec::new(); let mut i = 0;
                    while i < r.len() { let mut j = i; while j + 1 < r.len() && r[j + 1] == r[j] + 1 { j += 1; } v.push(format!("[{},{}]", r[i], r[j])); i = j + 1; }
                    format!("x{x}:{}", v.join(""))
                }).collect();
                if !row.is_empty() { println!("  l={l} size={} {}", regs[l][0].len(), row.join("  ")); }
            }
        }
        // subtree sizes and min/max, bottom up
        let mut cnt: Vec<Vec<usize>> = (0..=k).map(|l| vec![0; 1 << l]).collect();
        let mut lo: Vec<Vec<u32>> = (0..=k).map(|l| vec![u32::MAX; 1 << l]).collect();
        let mut hi: Vec<Vec<u32>> = (0..=k).map(|l| vec![0; 1 << l]).collect();
        for l in (0..=k).rev() {
            for x in 0..(1usize << l) {
                let r = &regs[l][x];
                let (mut c, mut a, mut b) = (r.len(), r.first().copied().unwrap_or(u32::MAX), r.last().copied().unwrap_or(0));
                if l < k { for y in [2 * x, 2 * x + 1] { c += cnt[l + 1][y]; a = a.min(lo[l + 1][y]); b = b.max(hi[l + 1][y]); } }
                cnt[l][x] = c; lo[l][x] = a; hi[l][x] = b;
                if c > 0 && (b - a + 1) as usize != c { noncontig += 1; }
                if l < k && cnt[l + 1][2 * x] > 0 && cnt[l + 1][2 * x + 1] > 0 && hi[l + 1][2 * x] > lo[l + 1][2 * x + 1] { order_bad += 1; }
            }
        }
        // A (own registers below the left child's subtree; all of them if the children are empty) and M
        let mut cur_a: Vec<Vec<i64>> = (0..=k).map(|l| vec![0; 1 << l]).collect();
        let mut cur_m: Vec<Vec<i64>> = (0..=k).map(|l| vec![0; 1 << l]).collect();
        let mut cur_z: Vec<Vec<i64>> = (0..=k).map(|l| vec![0; 1 << l]).collect();
        let mut kids: Vec<Vec<bool>> = (0..=k).map(|l| vec![false; 1 << l]).collect();
        for l in 0..=k {
            for x in 0..(1usize << l) {
                let r = &regs[l][x];
                if l < k && cnt[l + 1][2 * x] > 0 && cnt[l + 1][2 * x + 1] > 0 {
                    let av = r.iter().filter(|&&w| w < lo[l + 1][2 * x]).count() as i64;
                    let zv = r.iter().filter(|&&w| w > hi[l + 1][2 * x + 1]).count() as i64;
                    cur_a[l][x] = av; cur_m[l][x] = r.len() as i64 - av - zv; cur_z[l][x] = zv; kids[l][x] = true;
                } else { cur_a[l][x] = r.len() as i64; cur_z[l][x] = r.len() as i64; }
            }
        }
        // oracle: closed-form placement from per-level tables only
        {
            let tt = t; // stage index of regs; tables for the split of stage u are at index u
            let size = |u: usize, l: usize| -> i64 { if l > k { 0 } else { sz_t.get(u).map(|v| v[l]).unwrap_or_else(|| regs[l][0].len() as i64) } };
            let szn = |l: usize| -> i64 { if l > k { 0 } else { regs[l][0].len() as i64 } };
            // subtree sizes at stage tt
            let mut nsub = vec![0i64; k + 2];
            for l in (0..=k).rev() { nsub[l] = szn(l) + 2 * nsub[l + 1]; }
            // M(u, l) for a bag at stage u level l (u >= 1): top + f of the children's split at stage u-1
            let mm = |u: usize, l: usize| -> i64 { if l + 1 > k { 0 } else { top_t[u - 1][l + 1] + f_t[u - 1][l + 1] } };
            // A(u, l, x) for a nonempty bag with children (u >= 1)
            fn a_of(u: usize, l: usize, x: usize, f_t: &Vec<Vec<i64>>, h_t: &Vec<Vec<i64>>, mm: &dyn Fn(usize, usize) -> i64, k: usize) -> i64 {
                let cf = if l + 1 <= k { f_t[u - 1][l + 1] } else { 0 };
                if l == 0 { return cf; }
                let pa = a_of(u - 1, l - 1, x / 2, f_t, h_t, mm, k);
                pa + if x % 2 == 1 { mm(u - 1, l - 1) - h_t[u - 1][l - 1] } else { 0 } - f_t[u - 1][l - 1] + cf
            }
            let _ = size;
            for l in 0..=k {
                for x in 0..(1usize << l) {
                    for (j, &w) in regs[l][x].iter().enumerate() {
                        // descend
                        let (mut cl, mut cx, mut st) = (0usize, 0usize, 0i64);
                        let w = w as i64;
                        let res = loop {
                            let own = szn(cl);
                            let haskids = cl < k && nsub[cl + 1] > 0;
                            if !haskids { break (cl, cx, w - st); }
                            let (a, m) = if own == 0 { (0, 0) } else { (a_of(tt, cl, cx, &f_t, &h_t, &mm, k), mm(tt, cl)) };
                            let lsub = nsub[cl + 1];
                            let r = w - st;
                            if r < a { break (cl, cx, r); }
                            if r < a + lsub { st += a; cl += 1; cx = 2 * cx; continue; }
                            if r < a + lsub + m { break (cl, cx, r - lsub); }
                            if r < a + 2 * lsub + m { st += a + lsub + m; cl += 1; cx = 2 * cx + 1; continue; }
                            break (cl, cx, r - 2 * lsub);
                        };
                        if res == (l, x, j as i64) { orc_ok += 1 } else {
                            orc_bad += 1;
                            if std::env::var("ORC").is_ok() && orc_bad <= 6 { println!("oracle t={tt} w={w}: got {res:?} want ({l},{x},{j})"); }
                        }
                    }
                }
            }
        }
        // imbalance D = (piece below) − (piece above) of each new bag, against the crude bound
        {
            let tt = t;
            let mut cr = vec![0i64; k + 1];
            let mut ln = vec![0i64; k + 1];
            for l in 1..=k {
                if tt >= 2 && l >= 2 {
                    let hpp = h_t[tt - 2][l - 2];
                    let delta = (hpp + 1) / 2 - f_t[tt - 1][l - 1];
                    if fl.get(l + 1).copied().unwrap_or(0) >= 20 && hpp > 0 { let r = delta.abs() as f64 / fl[l + 1] as f64; if r > worst_delta { worst_delta = r; } }
                    let e = top_t[tt - 2][l] - f_t[tt - 2][l];
                    let add = delta.abs() + e.max(hpp % 2);
                    if h_t[tt - 1][l - 1] > 0 { let key = fl.get(l + 1).copied().unwrap_or(0).min(40) as usize; let a = &mut addby[key]; a.0 = a.0.max(add); a.1 = a.1.max(e.max(hpp % 2)); a.2 += 1; }
                    cr[l] = if h_t[tt - 1][l - 1] == 0 { 0 } else if hpp == 0 { add } else { crude_t[tt - 2][l - 1] + add };
                    ln[l] = if h_t[tt - 1][l - 1] == 0 { 0 } else if hpp == 0 { 1 } else { len_t[tt - 2][l - 1] + 1 };
                } else { cr[l] = 0; }
            }
            for l in 0..k {
                let room = fl[l + 1].saturating_mul(2).saturating_sub(1);
                for x in 0..(1usize << l) {
                    if regs[l][x].is_empty() || !kids[l][x] { continue; }
                    let d = cur_a[l][x] - cur_z[l][x] - (fl[l + 1] - topl[l + 1][2 * x]);
                    { let key = fl[l + 1].min(40) as usize; let c = &mut chain[key]; c.0 = c.0.max(ln[l]); c.1 = c.1.max(cr[l]); c.2 += 1; }
                    { let fc = fl[l + 1]; let key = fc.min(40) as usize; if key < 41 { let e = &mut dby[key]; e.0 = e.0.max(d.abs()); e.1 += 1; } }
                    if room > 0 {
                        worst_d = worst_d.max(d.abs() as f64 / room as f64);
                        worst_c = worst_c.max(cr[l] as f64 / room as f64);
                        if room >= 40 { worst_c40 = worst_c40.max(cr[l] as f64 / room as f64); }
                        if cr[l] > room && std::env::var("CR").is_ok() && shown < 10 { shown += 1;
                            println!("  crude>room t={tt} l={l} x={x}: |D|={} crude={} room={room} size={}", d.abs(), cr[l], regs[l][x].len()); }
                        if (d.abs() > cr[l]) { crude_bad += 1; }
                    }
                }
            }
            crude_t.push(cr);
            len_t.push(ln);
        }
        // one-stage recurrence, with the parent's f, h from this split (fl, hl)
        if !prev_a.is_empty() {
            for l in 0..k {
                for x in 0..(1usize << l) {
                    if regs[l][x].is_empty() || !kids[l][x] { continue; }
                    let cf = if l + 1 <= k { fl[l + 1] } else { 0 };
                    let (c0, c1) = (2 * x, 2 * x + 1);
                    let mut lin_a = cf; let mut pa_part = 0;
                    if l > 0 {
                        let (pa, pm) = (prev_a[l - 1][x / 2], prev_m[l - 1][x / 2]);
                        let (pf, ph) = (fl[l - 1], hl[l - 1][x / 2]);
                        let raw = if x % 2 == 0 { pa - pf } else { pa + pm - pf - ph };
                        let sp = (2 * ph + pf + pf).max(1) as f64;
                        let m1 = raw as f64 / sp; let m2 = (ph - raw) as f64 / sp;
                        if pa + pm + prev_z[l - 1][x / 2] > 0 { if m1 < marg[0] { marg[0] = m1; } if m2 < marg[1] { marg[1] = m2; } }
                        if std::env::var("TIGHT").is_ok() && (raw == 0 || raw == ph) && tight < 12 { tight += 1;
                            println!("tight t={t} l={l} x={x}: raw={raw} pa={pa} pm={pm} pf={pf} ph={ph} pz={} parent kids={}", prev_z[l-1][x/2], pkids[l-1][x/2]); }
                        pa_part = raw.clamp(0, ph);
                        if raw != pa_part { clamp_p += 1; }
                        lin_a += raw;
                    }
                    let ca = prev_a[l + 1][c0];
                    let pred = pa_part + cf.min(ca);
                    if cf > ca { clamp_c += 1; }
                    if regs[l + 1][c0].len() > 0 || cf > 0 {
                        let sc = (prev_a[l + 1][c0] + prev_m[l + 1][c0] + prev_z[l + 1][c0]).max(1) as f64;
                        let m3 = (ca - cf) as f64 / sc; let m4 = (prev_z[l + 1][c0] - topl[l + 1][c0]) as f64 / sc;
                        if m3 < marg[2] { marg[2] = m3; } if m4 < marg[3] { marg[3] = m4; }
                    }
                    let predm = if l < k { topl[l + 1][c0].min(prev_z[l + 1][c0]) } else { 0 } + cf.min(prev_a[l + 1][c1]);
                    if pred == cur_a[l][x] && predm == cur_m[l][x] { rec_ok += 1 } else {
                        rec_bad += 1;
                        if std::env::var("REC").is_ok() && rec_bad <= 8 {
                            println!("t={t} l={l} x={x}: A={} pred {pred} (lin {lin_a}); M={} pred {predm}", cur_a[l][x], cur_m[l][x]);
                        }
                    }
                }
            }
        }
        prev_a = cur_a; prev_m = cur_m; prev_z = cur_z; pkids = kids;
        if gc * cap(t, k - 2) < 1.0 || t > 400 { break; }
    }
    {
        // final placement: per-level sizes, and whether the level-(k−3) subtrees tile [0, 2^k) in order
        let sizes: Vec<usize> = (0..=k).map(|l| regs[l][0].len()).collect();
        let l3 = k - 3;
        let mut sub: Vec<Vec<u32>> = vec![Vec::new(); 1 << l3];
        for l in l3..=k { for x in 0..(1usize << l) { sub[x >> (l - l3)].extend(regs[l][x].iter().copied()); } }
        let nn = sub[0].len();
        let mut tile = true;
        for (x, s) in sub.iter_mut().enumerate() {
            s.sort_unstable();
            if s.len() != nn || s.iter().enumerate().any(|(i, &w)| w as usize != x * nn + i) { tile = false; }
        }
        println!("final sizes by level {sizes:?}; level-(k-3) subtrees tile [0, 2^k) by length {nn}: {tile}");
    }
    println!("k={k} stages={t}: non-contiguous subtrees {noncontig}, left/right order violations {order_bad}, odd bags {odd}");
    println!("  min margins / bag size: parent below {:.4} above {:.4}; child low {:.4} high {:.4}", marg[0], marg[1], marg[2], marg[3]);
    println!("  imbalance: max |D|/(2f_c−1) {worst_d:.3}, max crude/(2f_c−1) {worst_c:.3} ({worst_c40:.3} when 2f_c−1 ≥ 40), crude bound broken {crude_bad}");
    println!("  max |δ|/f_c {worst_delta:.3} (f_c ≥ 20); max size/cap {worst_scap:.3} (cap ≥ 20)");
    println!("  max |D| by f_c (0..40, count): {:?}", dby.iter().enumerate().filter(|(_, e)| e.1 > 0).map(|(i, e)| (i, e.0, e.1)).collect::<Vec<_>>());
    println!("  oracle: {orc_ok} wires placed right, {orc_bad} wrong");
    println!("  recurrence: {rec_ok} hold, {rec_bad} fail; parent clamp active {clamp_p}, child min active {clamp_c}");
    println!("chain by f_c (max terms, max crude, bags):");
    for (f, c) in chain.iter().enumerate() { if c.2 > 0 { println!("  f_c={f}{}: {} {} {}", if f == 40 { "+" } else { "" }, c.0, c.1, c.2); } }
    println!("step term by f_c (max add, max parity part, steps):");
    for (f, c) in addby.iter().enumerate() { if c.2 > 0 { println!("  f_c={f}{}: {} {} {}", if f == 40 { "+" } else { "" }, c.0, c.1, c.2); } }
}
