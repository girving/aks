#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[dependencies]
num-bigint = "0.4"
[profile.dev]
opt-level = 3
---
//! Checks the subtree-start step of `AKS/Uniform/BagPlaceStep.lean` (`nextS`) and the subtree intervals
//! of `AKS/Uniform/BagPlaceInv.lean` against a simulation. Based on the check of the Lean spec of the bag placement oracle (`AKS/Uniform/BagPlace.lean`) against a
//! simulation of the bag tree (`AKS/Bags/Network.lean`), for `seiferasParams` and `n = 2^k`.
//! The spec is mirrored literally: `bagCard` by its recurrence, `fringe` with an exact floor,
//! natural-number (truncating) subtraction, `bagA` by recursion on the level with stage `u - 1`,
//! and the descent `descStep` iterated `k + 1` times from `(0, 0, 0, false)`.
//! Usage: `bag-substart.rs kmin kmax`.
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
}


impl Spec {
    // subtree start by the descent recurrence (spec a', m')
    fn st(&self, t: usize, l: usize, x: u128) -> u128 {
        if l == 0 { return 0; }
        let (pl, px) = (l - 1, x / 2);
        let s = self.st(t, pl, px);
        let own = self.c(t, pl);
        let (a, m) = if own == 0 { (0, 0) } else { (self.a(t, pl, px), self.m(t, pl)) };
        if x % 2 == 0 { s + a } else { s + a + self.n(t, l) + m }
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
        let spec = Spec::new(k, stages + 1);
        let mut regs: Vec<Vec<Vec<u32>>> = (0..=k).map(|l| vec![Vec::new(); 1 << l]).collect();
        regs[0][0] = (0..n as u32).collect();
        let (mut ok, mut bad, mut fbad) = (0usize, 0usize, 0usize);
        for t in 0..=stages {
            // subtree intervals
            for l in 0..=k { for x in 0..(1usize << l) {
                let mut all: Vec<u32> = Vec::new();
                for d in l..=k { for y in (x << (d - l))..((x + 1) << (d - l)) { all.extend(&regs[d][y]); } }
                all.sort_unstable();
                let nn = spec.n(t, l); let s0 = spec.st(t, l, x as u128);
                let good = all.len() as u128 == nn && all.iter().enumerate().all(|(i, &w)| w as u128 == s0 + i as u128);
                if good { ok += 1 } else { bad += 1; if bad <= 5 { println!("k={k} t={t} ({l},{x}) interval wrong"); } }
                // step formula for S' at t+1
                let n1 = spec.n(t + 1, l);
                if n1 != 0 {
                    let sp = if l == 0 { spec.st(t, 0, 0) }
                        else if (t + l) % 2 == 0 { spec.st(t, l, x as u128) + spec.f(t, l) }
                        else { let p = spec.st(t, l - 1, (x / 2) as u128) + spec.f(t, l - 1);
                               if x % 2 == 1 { p + spec.h(t, l - 1) + spec.n(t, l) } else { p } };
                    if sp != spec.st(t + 1, l, x as u128) { fbad += 1; if fbad <= 5 { println!("k={k} t={t} ({l},{x}) formula {sp} vs {}", spec.st(t+1,l,x as u128)); } }
                    // N identity
                    let fromp = if l == 0 { 0 } else { spec.h(t, l - 1) };
                    let spc = sub(spec.c(t, l), 2 * spec.h(t, l));
                    if l > 0 && n1 + spc != spec.n(t, l) + fromp { println!("N identity fails k={k} t={t} l={l}"); }
                }
            }}
            if t == stages { break; }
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
        println!("k={k}: intervals ok {ok} bad {bad}; S' formula bad {fbad}");
    }
}
