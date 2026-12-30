# Depth Constant: Notes and Routes

Working notes on lowering the depth constant `C` in `depth ≤ C · ⌈log₂ n⌉`
(and the matching size constant). Search scripts live in `scripts/constants/`.

## Model

```
C ≈ L · S
L = ln(2A) / ln(1/ν)            stages per tree level (Lean used ⌈L⌉ = stagesFactor)
S = (K + 2) · H(ε₀)             separator depth, K = numSepLevels(γ) + 1
ε₀ = ε / (K + 1)                per-halver error (sepTotalLayers = K + 1)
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
| **Proved in Lean** (`seiferasParams_depth_eq`) | **26730** |

Proved parameters: `A = 91/8, γ = 1/256, ε = 1/225, ν = 497/1250`, stages per level
`sa/sb = 1223/361 ≈ 3.388` (`L = 3.38776`); `K = 8`, `ε₀ = 1/2025`; halver `LPS.cfg2025`:
`p = 509, T = 3, a = 14, l = 9, J ∈ [16000, 2¹⁴]`, depth `789 = 276 + 3 · 171`;
`C = ⌈1223 · 7890 / 361⌉ = 26730`, size constant `⌈5 · 789 · 1223 / 361⌉ = 13365`.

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
- **Size:** generalize the bag tree to any `n` (chosen 30 December 2026).
