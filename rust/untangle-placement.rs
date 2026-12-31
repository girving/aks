#!/usr/bin/env -S cargo +nightly -Zscript
---
[package]
edition = "2024"
[profile.dev]
opt-level = 3
---
//! Uniformity of `runMerger` (`AKS/Halver/BlockMerge.lean`): `untangle` places the wires of
//! `bitonicRuns a l` by `slotRow`, reversing comparators that point the wrong way.
//!
//! Key fact: `untangle` runs the network on the placement itself, read as values: after a
//! comparator `(i, j)` the placement holds `min` at `i` and `max` at `j`. So the placement after
//! `t` layers is `exec_t f`, and by the threshold (0-1) principle its entry at slot `s` is the
//! least `r` with `exec_t [f > r] s = false`. On 0-1 inputs that are sorted runs, every block of
//! a bitonic merge is a cyclic interval of trues, tracked with O(1) numbers per layer, so the
//! partner of a physical row is computable with polylog arithmetic.
//!
//! This checks that algorithm against direct simulation of `untangle`, layer by layer.
//! Usage: untangle-placement.rs [max_a] [max_l]

fn layers(a: u32, l: u32) -> Vec<u64> {
    // masks of bitonicRuns a l, layer by layer
    let mut v = vec![];
    for m in 0..l {
        let k = a + m;
        v.push((1u64 << (k + 1)) - 1);
        for e in (0..k).rev() {
            v.push(1u64 << e);
        }
    }
    v
}

struct P {
    d: u64,
    r: u64,
    a: u32,
    l: u32,
}

impl P {
    fn n(&self) -> u64 {
        1 << (self.a + self.l)
    }
    fn slot_row(&self, x: u64) -> u64 {
        let (i, j) = (x >> self.a, x & ((1 << self.a) - 1));
        if i < self.d && i + self.d * j < self.r { i + self.d * j } else { self.r + x }
    }
    fn slot_row_inv(&self, q: u64) -> u64 {
        if q < self.r { ((q % self.d) << self.a) + q / self.d } else { q - self.r }
    }
    /// #{q < n : q mod D ∈ [lo, hi)}
    fn cnt(&self, n: u64, lo: u64, hi: u64) -> u64 {
        let hi = hi.min(self.d);
        if lo >= hi {
            return 0;
        }
        (n / self.d) * (hi - lo) + (n % self.d).min(hi).saturating_sub(lo)
    }
    /// Real slots of run `i`.
    fn run_len(&self, i: u64) -> u64 {
        self.cnt(self.r, i, i + 1)
    }
    /// #{slots x in runs [i0, i1) with f x ≤ t}
    fn zeros(&self, i0: u64, i1: u64, t: u64) -> u64 {
        let real = self.cnt((t + 1).min(self.r), i0, i1);
        if t < self.r {
            return real;
        }
        // padding slots x ≤ X := t - R in the block
        let x = t - self.r;
        let lo = i0 << self.a;
        let hi = i1 << self.a;
        if x < lo {
            return real;
        }
        let xe = (x + 1).min(hi); // slots [lo, xe)
        let xr = xe >> self.a; // runs fully below xe start at ... runs [i0, xr) full
        let mut real_le = self.cnt(self.r, i0, xr);
        if xr < i1 && (xr << self.a) < xe {
            real_le += self.run_len(xr).min(xe - (xr << self.a));
        }
        real + (xe - lo) - real_le
    }
    /// exec_t [f > th] at slot s
    fn bit(&self, t: usize, s: u64, th: u64) -> bool {
        // find level and step
        let mut t0 = 0usize;
        let mut m = 0u32;
        while m < self.l {
            let k = self.a + m;
            let len = 1 + k as usize;
            if t < t0 + len {
                break;
            }
            t0 += len;
            m += 1;
        }
        if m == self.l {
            // all sorted: block = whole
            let z = self.zeros(0, 1 << self.l, th);
            return s >= z;
        }
        let k = self.a + m;
        let e = t - t0; // layers of this level done
        let h = 1u64 << k;
        let blk = s >> (k + 1);
        let runs = 1u64 << m;
        let zl = self.zeros(2 * blk * runs, (2 * blk + 1) * runs, th);
        let zr = self.zeros((2 * blk + 1) * runs, (2 * blk + 2) * runs, th);
        let off = s & ((h << 1) - 1);
        if e == 0 {
            return if off < h { off >= zl } else { off - h >= zr };
        }
        // after cross: half containing s
        let (mut st, mut len) = if off < h {
            (zl, h.saturating_sub(zl + zr))
        } else {
            (zr % h, h.min(2 * h - zl - zr))
        };
        let mut size = h;
        let mut loc = off & (h - 1);
        for _ in 1..e {
            let half = size / 2;
            if loc < half {
                len = len.saturating_sub(half);
            } else {
                len = len.min(half);
                loc -= half;
            }
            st %= half;
            size = half;
        }
        (loc + size - st) % size < len
    }
    /// label at slot s after t layers
    fn fwd(&self, t: usize, s: u64) -> u64 {
        let (mut lo, mut hi) = (0u64, self.r + self.n()); // least th with bit false, in [lo, hi)
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.bit(t, s, mid) { lo = mid + 1 } else { hi = mid }
        }
        lo
    }
    fn pos(&self, ls: &[u64], t: usize, q: u64) -> u64 {
        let mut u = self.slot_row_inv(q);
        for (t1, &mk) in ls.iter().enumerate().take(t) {
            let v = u ^ mk;
            if v >= self.n() {
                continue;
            }
            let lab = self.fwd(t1, v);
            if (u < v && lab < q) || (u > v && lab > q) {
                u = v;
            }
        }
        u
    }
    fn partner(&self, ls: &[u64], t: usize, q: u64) -> Option<u64> {
        let u = self.pos(ls, t, q);
        let v = u ^ ls[t];
        if v >= self.n() {
            return None;
        }
        let p = self.fwd(t, v);
        if p < self.r { Some(p) } else { None }
    }
}

fn main() {
    let args: Vec<u32> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let max_a = *args.first().unwrap_or(&3);
    let max_l = *args.get(1).unwrap_or(&3);
    let (mut cases, mut checks, mut revs, mut nonxross) = (0u64, 0u64, 0u64, 0u64);
    for a in 0..=max_a {
        for l in 1..=max_l {
            let ls = layers(a, l);
            for d in 1..=(1u64 << l) {
                for r in 1..=(d << a) {
                    let p = P { d, r, a, l };
                    let n = p.n();
                    let mut f: Vec<u64> = (0..n).map(|x| p.slot_row(x)).collect();
                    for (t, &mk) in ls.iter().enumerate() {
                        // check fwd against simulation
                        for s in 0..n {
                            assert_eq!(p.fwd(t, s), f[s as usize], "fwd a{a} l{l} D{d} R{r} t{t} s{s}");
                        }
                        // simulate the layer
                        let mut part = vec![None; r as usize];
                        for w in 0..n {
                            let v = w ^ mk;
                            if v <= w || v >= n {
                                continue;
                            }
                            let (fw, fv) = (f[w as usize], f[v as usize]);
                            if fw > fv {
                                f.swap(w as usize, v as usize);
                                revs += 1;
                                if mk & (mk - 1) == 0 {
                                    nonxross += 1;
                                }
                            }
                            if fw < r && fv < r {
                                part[fw as usize] = Some(fv);
                                part[fv as usize] = Some(fw);
                            }
                        }
                        for q in 0..r {
                            assert_eq!(p.partner(&ls, t, q), part[q as usize], "partner a{a} l{l} D{d} R{r} t{t} q{q}");
                            checks += 1;
                        }
                    }
                    for s in 0..n {
                        assert_eq!(p.fwd(ls.len(), s), f[s as usize]);
                    }
                    cases += 1;
                }
            }
        }
    }
    println!("cases {cases}, partner checks {checks}, reversals {revs} (in single-bit layers {nonxross}): all agree");
}
