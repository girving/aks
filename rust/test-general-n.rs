#!/usr/bin/env -S cargo +nightly -Zscript
//! Bag-tree sorting for wire counts `n` that are not powers of two.
//!
//! Mirrors `AKS/Bags/Network.lean` (stage, split, fringe, capacity, numStages, finish) with
//! native intervals `[⌈x n / 2^l⌉, ⌈(x+1) n / 2^l⌉)` at level `l`, on `K = ⌊log₂ n⌋` levels.
//! Two split rules:
//!   - `even`: the Lean rule, `h = ⌊s/2⌋ − f` items to each child.
//!   - `push`: uneven by the residue: children get `a_L, a_R` chosen so that every subtree's
//!     deficit `N_c − |subtree(c)|` stays equal across a level (the odd item goes to the child
//!     with the larger native interval). Allocation depends only on counts, so it is oblivious.
//! Checks after every stage: the stranger bound `strangers_j(b) ≤ γ ε^(j−1) cap(t, l)`,
//! `|b| ≤ cap(t, l)`, and that the output is sorted after the finish step.
//! Separators: `perfect`, or `adv` (greedy adversary within the (γₑ, ε) fringe definition).
//!
//! Usage: test-general-n.rs [even|push] [perfect|adv|rev] n_lo n_hi trials
//! `rev`: exact separator, reversed inside each half. `push rev 2975 2975 1` breaks the stranger bound.

use std::env;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
}

static mut REV: bool = false;
const GAMMA: f64 = 1.0 / 256.0;
const EPS: f64 = 1.0 / 225.0;
const NU: f64 = 497.0 / 1250.0;
const A: f64 = 91.0 / 8.0;

fn gamma_c() -> f64 { GAMMA.max(1.0 / (A * A)) }

#[derive(Default, Clone)]
struct Stats {
    max_ratio: Vec<f64>,     // per j: max strangers / bound (bound ≥ tiny)
    viol: Vec<usize>,        // per j: violations
    cap_viol: usize,
    max_cap_ratio: f64,
    unsorted: usize,
    runs: usize,
    alloc_fail: usize,
    alloc_fail_nonempty: usize,
    max_deficit_spread: i64,
    count_spread_levels: usize,
    max_count_spread: usize,
    odd_small_cap: usize,
    odd_small_cap_parent_level: usize,
    spread_at: String,
    worst: String,
}

fn lo(n: usize, l: usize, x: usize) -> usize { (x * n + (1 << l) - 1) >> l }
fn native(n: usize, l: usize, r: usize) -> usize { (r << l) / n }

fn run(n: usize, push: bool, adv: bool, rng: &mut Rng, st: &mut Stats) {
    let k = (usize::BITS - 1 - n.leading_zeros()) as usize; // ⌊log₂ n⌋
    let cap = |t: usize, l: usize| n as f64 * NU.powi(t as i32) * A.powi(l as i32);
    let fringe = |t: usize, l: usize, s: usize| -> usize {
        if l == 0 { 0 } else if k <= l + 1 { s / 2 } else { (GAMMA * cap(t, l)).floor() as usize }
    };
    let mut ns = 0;
    while gamma_c() * cap(ns, k - 2) >= 1.0 { ns += 1; }
    // values: random permutation of ranks on registers
    let mut val: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() { let j = rng.below(i + 1); val.swap(i, j); }
    // bags[l][x] = registers
    let mut bags: Vec<Vec<Vec<usize>>> = (0..=k).map(|l| vec![Vec::new(); 1 << l]).collect();
    bags[0][0] = (0..n).collect();
    let size = |l: usize, x: usize| lo(n, l, x + 1) - lo(n, l, x);
    if st.max_ratio.is_empty() { st.max_ratio = vec![0.0; 8]; st.viol = vec![0; 8]; }
    for t in 0..ns {
        // subtree counts
        let mut sub: Vec<Vec<usize>> = (0..=k).map(|l| vec![0; 1 << l]).collect();
        for l in (0..=k).rev() {
            for x in 0..(1 << l) {
                let mut c = bags[l][x].len();
                if l < k { c += sub[l + 1][2 * x] + sub[l + 1][2 * x + 1]; }
                sub[l][x] = c;
            }
        }
        // allocations bottom-up: (to_left, to_right); up = s - aL - aR
        let mut alloc: Vec<Vec<(usize, usize)>> = (0..=k).map(|l| vec![(0, 0); 1 << l]).collect();
        for l in (0..=k).rev() {
            for x in 0..(1 << l) {
                let s = bags[l][x].len();
                let f = fringe(t, l, s);
                let h = (s / 2).saturating_sub(f);
                if l == k || k <= l + 1 { alloc[l][x] = (0, 0); continue; }
                if !push { alloc[l][x] = (h, h); continue; }
                let m = s.saturating_sub(2 * f);
                let (cl, cr) = (2 * x, 2 * x + 1);
                let up = |c: usize| { let (a, b) = alloc[l + 1][c]; bags[l + 1][c].len() - a - b };
                let rest_l = sub[l + 1][cl] as i64 - up(cl) as i64;
                let rest_r = sub[l + 1][cr] as i64 - up(cr) as i64;
                // want (N_L - rest_L - aL) == (N_R - rest_R - aR)
                let delta = (size(l + 1, cl) as i64 - rest_l) - (size(l + 1, cr) as i64 - rest_r);
                let mut tot = m as i64;
                if (tot - delta).rem_euclid(2) != 0 { tot -= 1; }
                if tot < delta.abs() {
                    st.alloc_fail += 1;
                    if m > 0 { st.alloc_fail_nonempty += 1; }
                    alloc[l][x] = (h, h); continue;
                }
                let al = (tot + delta) / 2;
                let ar = (tot - delta) / 2;
                // keep the parent's top fringe at least f: aL + aR ≤ s - 2f holds since tot ≤ m
                alloc[l][x] = (al as usize, ar as usize);
            }
        }
        // apply separators and splits
        let mut next: Vec<Vec<Vec<usize>>> = (0..=k).map(|l| vec![Vec::new(); 1 << l]).collect();
        for l in 0..=k {
            for x in 0..(1 << l) {
                let mut regs = bags[l][x].clone();
                regs.sort();
                let s = regs.len();
                let c2 = 2 * (s / 2);
                if c2 > 0 {
                    let mut vs: Vec<usize> = regs[..c2].iter().map(|&r| val[r]).collect();
                    vs.sort();
                    if adv {
                        let ge = GAMMA * cap(t, l) / c2 as f64; // effective gamma
                        let fb = ((ge * c2 as f64).floor() as usize).min(c2 / 2);
                        let (al, ar) = alloc[l][x];
                        let f = fringe(t, l, s);
                        // smallest items displaced to the right child's region (or middle end)
                        let mut cnt = 0usize;
                        let mut tgt = (f + al + ar).min(c2);
                        for j in 0..fb {
                            if (cnt + 1) as f64 <= EPS * (j + 1) as f64 && tgt > fb {
                                tgt -= 1; vs.swap(j, tgt); cnt += 1;
                            }
                        }
                        // halving errors: middle items cross to the other child, greedily within
                        // ε-halver bounds (of the j+1 smallest of the left part, ≤ ε(j+1) cross)
                        let mut cnt = 0usize;
                        let mut tgt = (f + al + ar).min(c2);
                        for j in 0..al {
                            if (cnt + 1) as f64 <= EPS * (j + 1) as f64 && tgt > f + al {
                                tgt -= 1; vs.swap(f + j, tgt); cnt += 1;
                            }
                        }
                        // largest items displaced to the left child's region
                        let mut cnt = 0usize;
                        let mut tgt = f.min(c2);
                        for j in 0..fb {
                            let pos = c2 - 1 - j;
                            if (cnt + 1) as f64 <= EPS * (j + 1) as f64 && tgt < c2 - fb {
                                vs.swap(pos, tgt); tgt += 1; cnt += 1;
                            }
                        }
                    }
                    if unsafe { REV } {
                        // exact separator, but arbitrary (reversed) order inside each half's middle
                        let ge = GAMMA * cap(t, l) / c2 as f64;
                        let fb = ((ge * c2 as f64).floor() as usize).min(c2 / 2);
                        vs[fb..c2 / 2].reverse();
                        vs[c2 / 2..c2 - fb].reverse();
                    }
                    for (i, &r) in regs[..c2].iter().enumerate() { val[r] = vs[i]; }
                }
                let f = fringe(t, l, s);
                let (al, ar) = alloc[l][x];
                for (i, &r) in regs.iter().enumerate() {
                    if i >= f && i < f + al { next[l + 1][2 * x].push(r); }
                    else if i >= f + al && i < f + al + ar { next[l + 1][2 * x + 1].push(r); }
                    else if l == 0 { next[0][0].push(r); }
                    else { next[l - 1][x / 2].push(r); }
                }
            }
        }
        bags = next;
        // check invariants after stage t+1
        let t1 = t + 1;
        // deficit spread among occupied subtrees at each level
        let mut sub2: Vec<Vec<usize>> = (0..=k).map(|l| vec![0; 1 << l]).collect();
        for l in (0..=k).rev() {
            for x in 0..(1 << l) {
                let mut c = bags[l][x].len();
                if l < k { c += sub2[l + 1][2 * x] + sub2[l + 1][2 * x + 1]; }
                sub2[l][x] = c;
            }
        }
        for l in 0..=k {
            let cs: Vec<usize> = bags[l].iter().map(|b| b.len()).collect();
            let sp = cs.iter().max().unwrap() - cs.iter().min().unwrap();
            if sp > 0 { st.count_spread_levels += 1; }
            if sp > st.max_count_spread { st.max_count_spread = sp; }
            if cap(t1, l) < A {
                for x in 0..(1usize << l) {
                    if cs[x] % 2 == 1 {
                        st.odd_small_cap += 1;
                        // is the level below empty (so this is the deepest occupied level)?
                        if l < k && bags[l + 1].iter().all(|b| b.is_empty()) { st.odd_small_cap_parent_level += 1; }
                    }
                }
            }
            let ds: Vec<i64> = (0..(1usize << l)).filter(|&x| sub2[l][x] > 0)
                .map(|x| size(l, x) as i64 - sub2[l][x] as i64).collect();
            if ds.len() >= 2 {
                let spread = ds.iter().max().unwrap() - ds.iter().min().unwrap();
                if spread > st.max_deficit_spread {
                    st.max_deficit_spread = spread;
                    st.spread_at = format!("n={} t={} l={} (k={})", n, t1, l, k);
                }
            }
        }
        for l in 0..=k {
            let cp = cap(t1, l);
            for x in 0..(1 << l) {
                let b = &bags[l][x];
                let r = b.len() as f64 / cp;
                if r > st.max_cap_ratio { st.max_cap_ratio = r; }
                if b.len() as f64 > cp + 1e-9 { st.cap_viol += 1; }
                for j in 1..8usize {
                    if j > l + 1 { break; }
                    let al = l + 1 - j;
                    let ax = x >> (j - 1);
                    let cntj = b.iter().filter(|&&r| native(n, al, val[r]) != ax).count();
                    let bound = GAMMA * EPS.powi(j as i32 - 1) * cp;
                    if cntj > 0 {
                        let rr = cntj as f64 / bound;
                        if rr > st.max_ratio[j] { st.max_ratio[j] = rr; }
                        if cntj as f64 > bound + 1e-9 {
                            st.viol[j] += 1;
                            if st.worst.is_empty() {
                                st.worst = format!("n={} t={} l={} x={} j={} count={} bound={:.3} |b|={} N={}",
                                    n, t1, l, x, j, cntj, bound, b.len(), size(l, x));
                            }
                        }
                    }
                }
            }
        }
    }
    // finish: sort each subtree at level k-3 among its registers
    let fl = k - 3;
    for x in 0..(1 << fl) {
        let mut regs = Vec::new();
        let mut stack = vec![(fl, x)];
        while let Some((l, xx)) = stack.pop() {
            regs.extend(bags[l][xx].iter().copied());
            if l < k { stack.push((l + 1, 2 * xx)); stack.push((l + 1, 2 * xx + 1)); }
        }
        regs.sort();
        let mut vs: Vec<usize> = regs.iter().map(|&r| val[r]).collect();
        vs.sort();
        for (i, &r) in regs.iter().enumerate() { val[r] = vs[i]; }
    }
    // ancestors of the finish level must be empty for the finish to sort
    let anc: usize = (0..fl).map(|l| bags[l].iter().map(|b| b.len()).sum::<usize>()).sum();
    if anc > 0 || (0..n).any(|i| val[i] != i) { st.unsorted += 1; let bad=(0..n).filter(|&i| val[i]!=i).count(); eprintln!("UNSORTED n={} k={} anc={} misplaced={}", n, k, anc, bad); }
    st.runs += 1;
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let push = a[1] == "push";
    let adv = a[2] == "adv";
    unsafe { REV = a[2] == "rev"; }
    let (lo_n, hi_n, trials): (usize, usize, usize) =
        (a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap());
    let mut rng = Rng(0x9E3779B97F4A7C15);
    let mut st = Stats::default();
    for _ in 0..trials {
        let n = lo_n + rng.below(hi_n - lo_n + 1);
        run(n, push, adv, &mut rng, &mut st);
    }
    println!("rule={} sep={} n∈[{},{}] runs={}", a[1], a[2], lo_n, hi_n, st.runs);
    println!("  unsorted runs: {}", st.unsorted);
    println!("  capacity violations: {}  max |b|/cap: {:.3}", st.cap_viol, st.max_cap_ratio);
    println!("  levels with unequal bag counts: {}  max spread: {}", st.count_spread_levels, st.max_count_spread);
    println!("  odd bags at small capacity (cap < A): {} (of them at the deepest occupied level: {})",
        st.odd_small_cap, st.odd_small_cap_parent_level);
    println!("  allocation failures: {} (with items to send: {})", st.alloc_fail, st.alloc_fail_nonempty);
    println!("  max deficit spread among occupied subtrees of a level: {} at {}", st.max_deficit_spread, st.spread_at);
    for j in 1..6 {
        println!("  j={}: violations {}  max ratio {:.3}", j, st.viol[j], st.max_ratio[j]);
    }
    if !st.worst.is_empty() { println!("  first violation: {}", st.worst); }
}
