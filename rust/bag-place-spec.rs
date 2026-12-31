#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[dependencies]
num-bigint = "0.4"
[profile.dev]
opt-level = 3
---
//! Checks the Lean spec of the bag placement oracle (`AKS/Uniform/BagPlace.lean`) against a
//! simulation of the bag tree (`AKS/Bags/Network.lean`), for `seiferasParams` and `n = 2^k`.
//! The spec is mirrored literally: `bagCard` by its recurrence, `fringe` with an exact floor,
//! natural-number (truncating) subtraction, `bagA` by recursion on the level with stage `u - 1`,
//! and the descent `descStep` iterated `k + 1` times from `(0, 0, 0, false)`.
//! Also checks the inverse `inv` (the wire of rank `r` in bag `(l, x)`) on every register.
//! Usage: `bag-place-spec.rs kmin kmax`.
use num_bigint::BigUint;

fn sub(a: u128, b: u128) -> u128 { a.saturating_sub(b) }

struct Spec { k: usize, card: Vec<Vec<u128>>, fr: Vec<Vec<u128>> }

impl Spec {
    fn new(k: usize, stages: usize) -> Spec {
        // fringe floor(γ cap) = floor(2^k 182^t 35^l / (202 · 625^t · 4^l)), exact
        let fr_int = |t: usize, l: usize| -> u128 {
            let num = (BigUint::from(1u32) << k) * BigUint::from(182u32).pow(t as u32) * BigUint::from(35u32).pow(l as u32);
            let den = BigUint::from(202u32) * BigUint::from(625u32).pow(t as u32) * BigUint::from(4u32).pow(l as u32);
            let q = num / den;
            u128::try_from(q).unwrap()
        };
        let fringe = |t: usize, l: usize, s: u128| -> u128 {
            if l == 0 { 0 } else if k <= l + 1 { s / 2 } else { fr_int(t, l) }
        };
        let w = k + 4; // levels 0..w-1 tabulated
        let mut card = vec![vec![0u128; w]; stages + 1];
        let mut fr = vec![vec![0u128; w]; stages + 1];
        card[0][0] = 1u128 << k;
        for t in 0..=stages {
            for l in 0..w { fr[t][l] = fringe(t, l, card[t][l]); }
            if t == stages { break; }
            for l in 0..w {
                let from_children = if l + 1 <= k { 2 * sub(card[t][l + 1], 2 * sub(card[t][l + 1] / 2, fr[t][l + 1])) } else { 0 };
                let from_parent = if l == 0 { sub(card[t][0], 2 * sub(card[t][0] / 2, fr[t][0])) }
                                  else { sub(card[t][l - 1] / 2, fr[t][l - 1]) };
                card[t + 1][l] = from_children + from_parent;
            }
        }
        Spec { k, card, fr }
    }
    fn c(&self, u: usize, l: usize) -> u128 { if l > self.k { 0 } else { self.card[u][l] } }
    fn f(&self, u: usize, l: usize) -> u128 { self.fr[u][l] }
    fn h(&self, u: usize, l: usize) -> u128 { sub(self.c(u, l) / 2, self.f(u, l)) }
    fn top(&self, u: usize, l: usize) -> u128 { sub(sub(self.c(u, l), self.f(u, l)), 2 * self.h(u, l)) }
    // bagM u l = top (u-1) (l+1) + f (u-1) (l+1)
    fn m(&self, u: usize, l: usize) -> u128 { let v = u.saturating_sub(1); self.top(v, l + 1) + self.f(v, l + 1) }
    // bagA u 0 x = f (u-1) 1; bagA u (l+1) x = aStep (u-1) l (x%2) (bagA (u-1) l (x/2))
    fn a(&self, u: usize, l: usize, x: u128) -> u128 {
        let v = u.saturating_sub(1);
        if l == 0 { return self.f(v, 1); }
        let l = l - 1;
        let b = x % 2;
        let pa = self.a(v, l, x / 2);
        sub(pa + b * self.m(v, l), self.f(v, l) + b * self.h(v, l)) + self.f(v, l + 2)
    }
    fn n(&self, t: usize, l: usize) -> u128 { if l > self.k { 0 } else { self.c(t, l) + 2 * self.n(t, l + 1) } }
    fn place(&self, t: usize, w: u128) -> (usize, u128, u128) {
        let (mut cl, mut cx, mut st, mut done) = (0usize, 0u128, 0u128, false);
        for _ in 0..=self.k {
            if done { continue; }
            let big_l = self.n(t, cl + 1);
            if big_l == 0 { done = true; continue; }
            let own = self.c(t, cl);
            let (a, m) = if own == 0 { (0, 0) } else { (self.a(t, cl, cx), self.m(t, cl)) };
            let r = sub(w, st);
            if r < a { done = true; }
            else if r < a + big_l { cl += 1; cx = 2 * cx; st += a; }
            else if r < a + big_l + m { st += big_l; done = true; }
            else if r < a + 2 * big_l + m { cl += 1; cx = 2 * cx + 1; st += a + big_l + m; }
            else { st += 2 * big_l; done = true; }
        }
        (cl, cx, sub(w, st))
    }
    // the inverse (`AKS/Uniform/BagStageInv.lean`: `invSpec`): the wire of rank `r` in bag `(l, x)`
    fn own(&self, t: usize, l: usize, x: u128) -> (u128, u128) {
        if self.c(t, l) == 0 { (0, 0) } else { (self.a(t, l, x), self.m(t, l)) }
    }
    fn start(&self, t: usize, l: usize, x: u128) -> u128 {
        if l == 0 { return 0; }
        let (px, b) = (x / 2, x % 2);
        let (a, m) = self.own(t, l - 1, px);
        self.start(t, l - 1, px) + if b == 0 { a } else { a + self.n(t, l) + m }
    }
    fn inv(&self, t: usize, l: usize, x: u128, r: u128) -> u128 {
        let (a, m) = self.own(t, l, x);
        let big_l = self.n(t, l + 1);
        self.start(t, l, x) + if r < a { r } else if r < a + m { big_l + r } else { 2 * big_l + r }
    }
}

fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (kmin, kmax) = (a.first().copied().unwrap_or(4), a.get(1).copied().unwrap_or(16));
    let (g, av, nu): (f64, f64, f64) = (1.0 / 202.0, 35.0 / 4.0, 182.0 / 625.0);
    let gc = g.max(1.0 / (av * av));
    for k in kmin..=kmax {
        let n = 1usize << k;
        let cap = |t: usize, l: usize| (n as f64) * nu.powi(t as i32) * av.powi(l as i32);
        let mut stages = 0; while !(gc * cap(stages, k - 2) < 1.0) { stages += 1; }
        let stages = stages + 2;
        let spec = Spec::new(k, stages);
        let mut regs: Vec<Vec<Vec<u32>>> = (0..=k).map(|l| vec![Vec::new(); 1 << l]).collect();
        regs[0][0] = (0..n as u32).collect();
        let (mut ok, mut bad, mut size_bad, mut maxv, mut inv_bad) = (0usize, 0usize, 0usize, 0u128, 0usize);
        for t in 0..=stages {
            // check sizes and placement of every wire at stage t
            for l in 0..=k { for x in 0..(1usize << l) { if regs[l][x].len() as u128 != spec.c(t, l) { size_bad += 1; } } }
            for l in 0..=k {
                for x in 0..(1usize << l) {
                    for (j, &w) in regs[l][x].iter().enumerate() {
                        let got = spec.place(t, w as u128);
                        if spec.inv(t, l, x as u128, j as u128) != w as u128 { inv_bad += 1; }
                        if got == (l, x as u128, j as u128) { ok += 1 } else {
                            bad += 1;
                            if bad <= 5 { println!("  k={k} t={t} w={w}: spec {got:?}, actual ({l},{x},{j})"); }
                        }
                    }
                }
            }
            for l in 0..=k { for x in [0u128, (1u128 << l) - 1] { if spec.c(t, l) > 0 && l <= t { maxv = maxv.max(spec.a(t, l, x)); } } }
            if t == stages { break; }
            // one stage: split by sorted position with Lean's fringe
            let mut next: Vec<Vec<Vec<u32>>> = (0..=k).map(|l| vec![Vec::new(); 1 << l]).collect();
            for l in 0..=k {
                for x in 0..(1usize << l) {
                    let r = &regs[l][x];
                    let s = r.len() as u128;
                    let f = if l == 0 { 0 } else if k <= l + 1 { s / 2 } else { spec.f(t, l) };
                    let h = sub(s / 2, f);
                    for (j, &w) in r.iter().enumerate() {
                        let j = j as u128;
                        if j < f || f + 2 * h <= j { if l == 0 { next[0][0].push(w) } else { next[l - 1][x / 2].push(w) } }
                        else if j < f + h { next[l + 1][2 * x].push(w) } else { next[l + 1][2 * x + 1].push(w) }
                    }
                }
            }
            for row in next.iter_mut() { for b in row.iter_mut() { b.sort_unstable(); } }
            regs = next;
        }
        println!("k={k} stages 0..={stages}: placed {ok} right, {bad} wrong; inverse wrong {inv_bad}; size mismatches {size_bad}; max A {maxv}");
    }
}
