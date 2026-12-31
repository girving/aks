# Depth Constant: Notes and Routes

Working notes on lowering the depth constant `C` in `depth ≤ C · ⌈log₂ n⌉`
(and the matching size constant). Searches are in Rust: `rust/search-multi.rs` (LPS degree
sequences), `rust/search-damped.rs` (exact parameters, confirmed in rationals), with the
bag-tree and separator constraints shared in `rust/constants/`. Sections below that cite
`scripts/constants/*.py` describe earlier models; those Python scripts were removed on
31 December 2026 and remain in git history.

## Model

```
C ≈ L · S
L = ln(2A) / ln(1/ν)            stages per tree level (Lean used ⌈L⌉ = stagesFactor)
S = (L + 1) · H(ε₀)             separator depth, L = sepLevels γ: least L with 2^(L+1) γ > 1
ε₀ = ε / (L + 1)                per-halver error
H(ε₀) = s(s+1)/2 + T · Σ_{i=1}^{l} min(a+i, s)   LPS block halver, minimized over (p, T, a, s)
```

`scripts/constants/search.py` searches all of this against the exact `Params`
constraints (`AKS/Bags/Params.lean`).

## Status (30 December 2026)

| Change | C |
|---|---|
| Committed (`47004df`) | 72039 = 7 · 15 · 686 + 9 |
| Separator recount (15 → K + 2 = 9 halver layers) | ≈ 43,200 |
| + parameter search keeping `γA² ≥ 1`, ⌈L⌉ | ≈ 29,200 |
| + real-valued L | ≈ 30,400 (different optimum) |
| + drop `γA² ≥ 1` (needs `νA ≥ 9/2`, convergence tweak), real L | ≈ 26,700 |
| Proved in Lean (`f63e42d`) | 26730 |
| Separator with disjoint prefix and suffix halvers (10 → L + 1 = 9 layers) | 24057 |
| Retuned for the new separator: `γ = 1/255`, `L = 7`, 8 layers | 21425 |
| Direct block separator (idea 5): one LPS block network per separator | **3460** |
| Damped rounding and padding counted once in the separator's mixing argument | **3055** |
| A different LPS degree in each merge round, on any row count | **2724** |
| Odd bag counts charged against the items above them (`hC3`, `hleaf`) | **2095** |

Proved parameters: `A = 91/8, γ = 1/256, ε = 1/225, ν = 497/1250`, stages per level
`sa/sb = 1223/361 ≈ 3.388` (`L = 3.38776`); `K = 8`, `ε₀ = 1/2025`; halver `LPS.cfg2025`:
`p = 509, T = 3, a = 14, l = 9, J ∈ [16000, 2¹⁴]`, depth `789 = 276 + 3 · 171`;
`C = ⌈1223 · 7890 / 361⌉ = 26730`, size constant `⌈5 · 789 · 1223 / 361⌉ = 13365`.

With the new separator (same parameters, `L = 8`): `C = ⌈1223 · 7101 / 361⌉ = 24057`
(`seiferasParams_depth_eq`), size constant `⌈4 · 789 · 1223 / 361⌉ = 10692`.

## New separator (idea 1, done)

Level `i` halves prefix and suffix of length `ℓ = max(T, ⌈m / 2^i⌉)`, `T = ⌊γ · 2m⌋`, splitting
at the next length `s`, with the halver on `2s` wires cut down to `ℓ` (`WindowStep.lean`). Since
`ℓ ≤ m` the two never overlap, so each level costs one halver depth. After `L` levels the
boundary is `T` once `⌈m / 2^L⌉ ≤ T`, true for `m ≥ sepSmall γ L = ⌈2^L / (2^(L+1) γ − 1)⌉`;
below that the separator is a bitonic sort (depth `sortDepth (2 · sepSmall)`, `45` here).
Size: one full halver plus `Σ ⌈m / 2^i⌉ ≤ 3m` per level sum, so `4 m d`.

Retuned (done): `scripts/constants/search.py` now models `L + 1` layers with `2^(L+1) γ > 1`.
Its optimum is `L = 7`, `γ` just above `1/256`, `A ≈ 11.3`, `H = 789`, real-valued C ≈ 21357;
the runner-up uses a `739`-deep halver at `γ ≈ 1/219` (C ≈ 21376), not worth a new config.
Proved: `A = 91/8, γ = 1/255, ε = 8/2025, ν = 3983/10000, sa/sb = 1300/383 ≈ 3.394`,
`C = ⌈1300 · 8 · 789 / 383⌉ = 21425`, size constant `⌈3156 · 1300 / 383⌉ = 10713` (up from
`10692`: the stage ratio rose from `3.388` to `3.394`, and size has no layer count to gain).

## Findings

- **Separator recount.** Prefix and suffix halvers at one level are disjoint unless
  `n/4 < 2^k m₀ ≤ n/2`, which holds for at most one level; levels with prefix longer
  than `n` are skipped. So depth ≤ `(K + 2) · H`, not `(2K + 1) · H`. Checked numerically
  over all even `n < 200000`: the worst case is exactly `K + 2` (small `n`, where the top
  level fires because of `⌊γn⌋`); large `n` gives `K + 1`.
- **Where `γA² ≥ 1` is used** (not in the paper):
  1. `numStages_pos`: trivial without it.
  2. `large_cap_leaf_slack`: needs `(ν − 1/(2A))·A ≥ 4`, i.e. `νA ≥ 9/2`. Replace by
     that constraint.
  3. `ancestor_bags_empty`: needs capacity < 1 two levels below the convergence level.
     Run stages until `γc · cap < 1` with `γc = max(γ, 1/A²)`; costs a constant number of
     stages, nothing asymptotically. `numStages_hfl` still works since `γc · A ≤ ν`.
- **Finish step** is bitonic sort on ≤ 8 wires: depth 6, bounded by 9 in Lean.
- **Powers of two in the halver.** Batcher sorters and merges have depth set by
  `⌈log₂ size⌉`, so a size just above a power of two costs as much as the next power.
  The block halver pads `p + 1` runs to `2^l` and blocks of `J` to `2^a`. With a 65/64
  prime gap, `J` can sit in `[64/65 · 2^a, 2^a]`, so little is wasted. Decoupling the sort
  size (`s < a + l`) helps at some ε₀ but not at the current optimum.
- **Halver depth is all Batcher.** The expander's edges cost no depth; the halver is one
  block sort plus `T` merges, and the block size depends only on `ε₀` (the LPS bound is
  independent of `q`). So the halver depth is a constant in `n`, set by `ε₀`.
- **Larger `p` doesn't help past `T = 3`.** Fewer rounds need much larger blocks, whose
  sort and merges cost more. Best depth per round count at `ε₀ ≈ 4.94·10⁻⁴`, `p ≤ 2²⁵`:

  | Rounds `T` | Best `p` | Depth |
  |---|---|---|
  | 1 | 8388593 | 1241 |
  | 2 | 8161 | 924 |
  | 3 | 509 | 789 |
  | 4 | 241 | 845 |
  | 5 | 113 | 861 |
- **Bitonic below the LPS threshold** covers sizes up to `2^c` with `c(c+1)/2 ≤ H`,
  i.e. `2^38` wires for `H = 789`; the LPS threshold is `≈ 2^34`, so no conflict.

## Routes not yet explored

- **Unequal error split** across separator layers instead of `ε / (K + 1)` each:
  halvers at different levels could use different ε₀ (check Seiferas Lemma 2's error sum).
- **Separator overlap level.** The one overlapping level costs a whole extra halver; a
  separator design that avoids it would give `K + 1`.
- **Cheaper merges.** The merge tree for `p + 1` runs costs `Σ (a + i)` per round; a
  multiway merge network, or a weaker merge that the halver proof still accepts, could help.
- **Is the full block sort needed?** It costs `s(s+1)/2 ≈ 276` of 789.
- **The two extra `hC4_eq1` terms** (`γ/A` and `2/(8A³ − 2A)`, not in the paper) cost about
  `1/A + 1/(4γA³)` in ν.
- **Tighter prime gaps** (`1 + 1/128` etc.) would narrow the `J` range slightly.
- **Size for general `n`: open.** Tried 30 December 2026, none asymptotic:
  - *Generalizing the bag tree* fails: with native intervals of unequal sizes, an odd bag of
    natives can't be split by a halver on `2⌊s/2⌋` registers, so one stranger reaches a child
    where the bound allows none. Even splits fail at once; residue-pushing splits keep deficits
    uniform and capacity fine, but an exact separator that is reversed inside each half still
    breaks the stranger bound, e.g. `n = 2975` (`rust/test-general-n.rs push rev 2975 2975 1`).
  - *Padding to `m·2^k`* breaks the leaf capacity slack: `(ν − 1/(2A))A ≈ 4.02` absorbs 4 items,
    not `4m`.
  - *`n = 2^K + r`*, Seiferas on `2^K` and recursion on `r` side by side, then one merge of depth
    `K + 1`: halves size, but depth becomes `26730⌊log₂ n⌋ + ⌈log₂ n⌉`, which beats
    `26730⌈log₂ n⌉` only for `n < 2^26730`. Built and proved, then reverted: asymptotically it
    trades the depth constant 26730 for 26731.
  - *Route 1, count real-to-real comparators in the padded network* (set aside 30 December 2026).
    Padding wires are the top positions of every bag, so only per-bag real counts matter.
    Simulated (k = 10–18): per stage at most `5n` halver-units, worst 99.7%. Holds only globally:
    a bag with few real wires costs up to `(5 + log₂(C/R))·R`. For the identity input, bags on
    one level stay ordered by wire index (so at most one mixed bag per level); a candidate
    inductive invariant is Q (bags with disjoint ranges are ordered, any levels) plus M (each
    subtree lies below/above its ancestor's upper/lower median), both 0 violations for k ≤ 12.
    "Every wire stays native" is false. The mixed-bag excess over `5R` reaches 11%, 13%, 15% of
    `n` for k = 10, 12, 14, absorbed by slack elsewhere (full bags average ≈ 3.2, not 5).

## Merge slack (noted 30 Dec 2026)

Each halver merge round combines `2^l` sorted runs of length `2^a` by a binary tree of bitonic
merges: depth `l·a + l(l+1)/2` (`171` for `a = 14, l = 9`), against a lower bound of about
`a + l = 23`. A shallower multiway merger is a real target. Also, the mixing argument
(`block_step_le`) only needs each block's zeros spread evenly over its `D` label classes between
rounds; only the last round needs a sorted block, so intermediate rounds could use a cheaper
balancing network.

## Idea 5: direct block separator

Generalizing `excess_shift_le` from threshold `1/2` to `γ` (take `s = γ − p − (Tδ+σ) + 2εp` in
`sum_excess_le`; worst case `p = γ`) gives a one-network `(γ, ε)`-separator under

    (1 − γ) β^{2T} + 4ε(Tδ + σ) ≤ 4ε²γ,

with the halver's `β^{2T} + 8ε(Tδ+σ) ≤ 4ε²` as `γ = 1/2`. It is then also an `ε`-halver.
Search: `scripts/constants/direct.py`.

Done. Lean: `block_excess_le_gen` (`BlockMixing.lean`), the padded version
(`BlockPadMixing.lean`), `blockNet_isSeparator` / `padNet_isSeparator` (`BlockSep.lean`,
`BlockPadSep.lean`), `LPS.halver_window_isSeparator` (`LPSSep.lean`, since generalized to `LPS.sepNet_window_isSeparator`), and the size-fitted family
`LPS.SepCfg.nets : SepNets γmin ε` (`BlockFamily.lean`), which sorts below `γmin` and below the
size threshold. The bag tree takes its separators from `Params.sep : SepNets γ ε`.

Exact search: `scripts/constants/block.py` (float scan over all LPS configs, then exact rationals
with `exact_near`). Optimum `p = 241, T = 4, a = 19, l = 8`, `Jlo = 516017`, depth `1130`;
`γ = 1/342, ε = 347/100000, A = 209/16, ν = 689/2000, sa/sb = 297/97`,
`C = ⌈297 · 1130 / 97⌉ = 3460` (float optimum ≈ 3459). Runner-ups: `p = 509, T = 4, a = 21`
(≈ 3465) and `a = 20` (≈ 3472). Size constant `⌈1130 · 297 / 97⌉ = 3460`: the block network's
size is only bounded by `n/2` times its depth.

## Damped rounding (31 Dec 2026): 3460 → 3055

Rounding errors per round have mean zero (zeros are conserved), so in `ℓ²` they are contracted by
the later rounds: deviation `≤ β^T √(p(1−p)) + Q`, `Q = δ (β + … + β^{T−1})`, plus the last
round's `δ` as a shift (`AKS/Separator/Damped.lean`). The `ℓ²` bound on the rounding does not
scale with the density `p`, so densities below `p₀` use the plain bound; on `[p₀, γ]` the
condition `(1+1/κ)Q² + (1+κ)B p(1−p) ≤ 4εp(c − δ − p) + 4ε²p²` is a convex quadratic in `p`
(AM-GM with `κ`), checked at both ends. The padding is counted only in the threshold row
(`σ = 2/R`, not `(A+1)/R`). Search: `rust/search-damped.rs 241 4 16 8` (0.5 s):
`G = 300, ε = 3967/10⁶, κ = 183/2500, p₀ = 1/600, βu = 1282991/10⁷, A = 49/4, ν = 147/400`,
ratio `278/87`, `C = ⌈278 · 956 / 87⌉ = 3055` (float optimum ≈ 3054). Per-round degrees
(`rust/search-rounds.rs`) model ≈ 2720 but need merges of runs of unequal length.

## Per-round degrees (31 Dec 2026): 3055 → 2724

Round `t` walks on the LPS graph of degree `p_t + 1` and merges `p_t + 1` runs; row `r` takes
edge `r mod (p_t + 1)`, so the row count `R` need not be a multiple of any degree, and the
merger (`AKS/Halver/BlockMerge.lean`) pads runs of unequal length. Rounding per round is
`(p_t + 2)/(2R)`; the damped sum is `Q = Σ_{k<T−1} δ_k Π_{s>k} β_s` (`AKS/Separator/Damped.lean`).
Fitting: `q` the next prime `1 (mod 4)` after `m / H`, `R = ⌈2m/(q+1)⌉ ≤ 2H`, and
`R ≥ Rlo = ⌊128 X₀ H / (65 X₀ + 64)⌋` (`AKS/Separator/BlockFamily.lean`). The condition is checked
once at `Rlo` and `γmin (1 − 1/Rlo)` and holds at every larger `R` and threshold
(`SepCond.toDamped`).

Search: `rust/search-multi.rs` over first-sort widths `c` and degree sequences (`rust/search-multi.rs 1000 4`, 5 s, on a coarse `γ, ε` grid), best
`c = 23`, primes `4093, 509, 61, 61`, `l = 12, 9, 6, 6`, `a = c − l`, depth `903`. Exact
parameters: `rust/search-damped.rs 4094 23 4093:12:11 509:9:14 61:6:17 61:6:17` (0.5 s):
`H = 4063232, Rlo = 7999517, X₀ = 4094` (above every round prime), small sizes sorted on
`2^35` wires (depth `630 ≤ 903`); `γ = 1/359, ε = 33245/10⁷, κ = 4818/10⁴, p₀ = 1/718`,
`A = 215/16, ν = 1679/5000`, ratio `941/312`, `C = ⌈941 · 903 / 312⌉ = 2724` (float optimum
≈ 2722). Size constant `2724/2 = 1362`.

## Bag-tree slack (31 Dec 2026)

`rust/bag-slack.rs 4094 23 4093:12:11 509:9:14 61:6:17 61:6:17` re-optimizes `γ` (with the
separator's least `ε`) and `A` after removing one constraint or term at a time (base `C ≈ 2722`):

| Removed | C | Note |
|---|---|---|
| `hleaf` alone | −1.6% | `hC3` binds next |
| odd items in `hC3` (`5/(2A)` → `1/(2A)`) and `hleaf` | **−29%** (≈ 1930) | half of them: −17% |
| `2γεA` (children's 2-strangers) | −7.7% | paper term, tight given the invariant |
| `2γεA/(1−(2εA)²)` (strangers in C's subtree) | −7.9% | paper term, tight given the invariant |
| `γ/A` (D-strangers in the deficit) | −4.6% | not in the paper; see below |
| `ε/(2A)` (halving errors) | −3.6% | paper term |
| second `1/(8A³−2A)` (parity) | −2.6% | not in the paper |

**Capacity has the most slack.** Bag sizes do not depend on the input (`bagCard p k t l`), so
`bagCard ≤ capacity` is arithmetic on a recurrence. `rust/bag-sizes.rs G A` simulates it: the
least `ν` that keeps it for `k ∈ [10, 40]` is about `4γA + 1/(2A) + 0.1/A` (e.g. `0.20` at the
current `γ = 1/359, A = 13.4`, where `hC3` and `hleaf` demand `0.336`). The proof charges `+2`
odd items per bag (two children each kicking up a middle item) against `cap ≥ A`, i.e. `2/A`,
and `hleaf` covers leaf children. Odd counts are common (about a third of nonempty bags), so
evenness is not the reason; the worst bags never combine odd children with a full parent.
Routes: a sharper invariant for the recurrence, or a network change that avoids odd kicks.

**Done (route 1): 2724 → 2095.** The counts at each level are the same in every bag, and
`Σ 2^l bagCard(l) = 2^k`, so an odd count at level `l + 1`, below an empty level `l`, needs
`Σ_{j<l} 2^j bagCard(j) ≥ 2^(l+1)` (`Sizes.two_pow_le_above_of_odd`). The capacities above give at
most `2^l cap(l)/(2A − 1)` (`sum_capacity_below`), so odd kicks only happen where
`cap ≥ 2(2A − 1)` and cost `1/(2A − 1)`: `hC3` is now `ν ≥ 4γA + 1/(2A) + 1/(2A − 1)`, with no
`cap ≥ A` case split. Bags with leaf children have `cap ≥ ν/γc` (`numStages_hfl`), so `hleaf`
is now `4γc ≤ ν(ν − 1/(2A))`. `rust/bag-odd.rs` measured the real excess (under 1 item, against
the 2 charged); the new `hC3` is still `≈ 0.02` above the simulated least `ν`.
`rust/search-damped.rs 4094 23 4093:12:11 509:9:14 61:6:17 61:6:17`: `γ = 1/202`,
`ε = 21694/10⁷`, `κ = 3618/10⁴`, `p₀ = 1/404`, `A = 35/4`, `ν = 182/625`, ratio `58/25`,
`C = ⌈58 · 903/25⌉ = 2095` (float optimum ≈ 2094). Size constant `⌈2095/2⌉ = 1048`. Searching
degree sequences again (`rust/search-multi.rs`) finds at best ≈ 2079, under 1% better.

**After 2095, the `hC4_eq1` terms look tight** (`rust/bag-slack.rs`, removing one at a time:
`γ/A` −11.5%, both parity terms −10.1%, `2γεA` and `2γεA/(1−(2εA)²)` −5.7% each, `ε/(2A)` −3.8%):
- `γ/A`: only D-strangers above D's interval matter, but nothing bounds that side below all of
  them; an adversary can put them all there.
- The second `1/(8A³−2A)` is the half item when `d` is odd; odd `d` needs `cap ≥ 4A³ − A`
  (the same conservation argument as for `hC3`), which is exactly what it charges.
- Sizes decaying faster than strangers (`ν_s < ν`) does not work: fringes are `⌊γ cap⌋` with
  the stranger capacity, so children's kicks would outgrow `cap_s`. Proving `bagCard ≤ μ cap`
  instead (needs `μ(ν − 1/(2A) − 1/(2A−1)) ≥ 4γA`, scales the size-derived terms by `μ`) gains
  nothing: the optimum stays at `μ = 1` (`bag-slack.rs` mode `mu`).

**`γ/A` is a correction to the paper.** Seiferas bounds the C-natives sent to B by
`(c − d/2)⁺` plus halving errors. With `s_high` strangers above D's interval, C-natives occupy
ranks down to `d/2 − (c + s_high − d/2)`, so even a perfect separator sends `c + s_high − d/2`
of them to B. The Lean proof charges all of D's strangers, `≤ γ cap/A`.


## Separator depth 903 (31 Dec 2026)

`903 = 23·24/2` (block sort) `+ 210 + 171 + 123 + 123` (merge rounds of degrees
`4094, 510, 62, 62`). The `ε²` wall: `quad1` needs `Πβ_t ≈ 2ε√γ`, and each round's Ramanujan bound
`2√p/(p+1)` loses a factor `2`, so `Σ log₂ p_t ≈ 2 log₂(1/Πβ) + 2T`; most of the depth is
`c · Σ l_t` (`759` of `903`).

**Early rounds on row groups (`rust/search-groups.rs`): under 1%.** Sorting `2^c` rows is sorting
groups and then merging them, so round `t` can run on groups of `2^(c − j_t)` rows (`j_t`
nonincreasing, last `0`) at the same total sorting cost, saving `l_t j_t` levels at `2^j_t` times
the rounding error. Damping (`Q`) contracts early errors, but the plain shift `Δ` for small
densities (`p ≤ p₀` in `excess_damped_le`) does not, which caps the groups at `j ≤ 2`: best
`C ≈ 2083` (groups `2^j = [1, 1, 1, 0]`, depth `876`) against `2094`; with `c = 24, 25` or other
degree sequences it does not beat whole blocks at `c = 23` either.

**Balancing instead of merging** (intermediate rounds only need balanced label classes): a
comparator on 0/1 values is a balancer, but balancing arbitrary 0/1 contents over `D` classes to
within `±1` seems as hard as sorting; sorting rows of the run matrix (`l(l+1)/2`) leaves class
imbalance up to the spread of the incoming runs, which is large in early rounds.

## Primes `5 mod 8` (noted 31 December 2026)

For the uniform network the column prime `q` is now `5 mod 8`, so `√−1 = ±2^((q−1)/4)` mod `q`.
The `65/64` gap for `5 mod 8` holds from `7362` on (least threshold, `rust/prime-chain.rs`), so
`X₀ = 7362` and small sizes are sorted on `2^36` wires (depth `666 ≤ 903`). The constant is
unchanged: `rust/search-damped.rs 7362 23 4093:12:11 509:9:14 61:6:17 61:6:17` still gives
`C = 2095` (the stored `Rlo = 7999517` still satisfies `hRlo`).
