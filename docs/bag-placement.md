# Bag placement oracle (notes, 31 December 2026)

Goal: a polylog program that, from `n`, a stage `t` and a wire `w`, finds the bag `(l, x)` holding `w`
after stage `t` and `w`'s rank among that bag's registers. The uniform bag stage needs it to run every
bag's separator as one parallel union (`AKS/Uniform/Union.lean`).

Checked in Rust (`rust/bag-subtree.rs`) with `seiferasParams` for `n = 2^k`, `k = 8 … 20`, every stage:
the oracle below places all 41,943,040 (wire, stage) pairs at `k = 20` correctly, and every fact listed
holds with no exceptions.

## Facts

Registers never move: a bag is a set of wire positions, and a split hands out the bag's registers by
sorted position. For a bag of size `s`, with `f` its fringe (`0` at the root, `⌊s/2⌋` at the two bottom
levels, otherwise `⌊γ·cap⌋`) and `h = ⌊s/2⌋ − f`: ranks `[0, f)` and `[f + 2h, s)` go to the parent
(`top = s − f − 2h ∈ {f, f + 1}` registers at the top), `[f, f + h)` to the left child and `[f + h, f + 2h)`
to the right child.

1. **Uniform sizes.** Bag sizes depend only on `(t, l)` (the `bagCard` recurrence); levels alternate
   between empty and nonempty.
2. **Subtrees are intervals.** After every stage, the registers of a bag's whole subtree form one
   interval, the left child's subtree before the right one's.
3. **Three own intervals.** So a bag with nonempty child subtrees owns `A` registers below its left
   child's subtree, `M` between the two, and `Z` above the right child's.
4. **Recurrence.** A new bag `(l, x)` at stage `t` gets a piece of its parent `P = (l − 1, ⌊x/2⌋)` and
   the fringes of its old children `C₀ = (l + 1, 2x)`, `C₁ = (l + 1, 2x + 1)`. With all quantities taken
   at stage `t − 1`:
   - `A(t, l, x) = [l > 0]·(A_P + [x odd]·(M_P − h_P) − f_P) + f_C`
   - `M(t, l) = top_C + f_C`
   - `Z = s − A − M`
   where `f_C`, `top_C` belong to level `l + 1`. These hold provided the following *no-clamp* conditions
   hold, and they always did:
   - each nonempty bag `B` with children has `f_B ≤ A_B ≤ ⌊s_B/2⌋` and `top_B ≤ Z_B ≤ ⌈s_B/2⌉`
     (the left piece straddles the left gap and the right piece the right gap; the fringes come from
     the outer intervals only).
   The smallest slack measured, as a fraction of the bag size, is 0.16 to 0.17 on the parent side and
   0.26 to 0.28 on the child side (nonempty bags only).
5. **Additive in the bits of `x`.** Unrolling 4, `A(t, l, x)` is a sum over the `l` ancestors of terms
   that depend only on `(stage, level)`, plus, for each set bit `j` of `x`, `M − h` of the ancestor at
   stage `t − 1 − j`, level `l − 1 − j`. `M` does not depend on `x` at all.

## The oracle

Tables over `(stage, level)`, all `O(log n)` by `O(log n)`: sizes `s` (from `bagCard`), `f`, `h`, `top`,
`M`, and subtree sizes `N(t, l) = s(t, l) + 2·N(t, l + 1)`. Then descend from the root with subtree
start `S = 0`: at bag `(l, x)` with `a = A(t, l, x)` (by 4, `O(l)` steps; `a = M = 0` for an empty bag)
and `L = N(t, l + 1)`, compare `r = w − S` against `a`, `a + L`, `a + L + M`, `a + 2L + M`: own register of
rank `r`, descend left with `S += a`, own register of rank `r − L`, descend right with
`S += a + L + M`, or own register of rank `r − 2L`. A bag whose children's subtrees are empty owns
everything in its interval. Cost: `O(log² n)` arithmetic steps on `O(log² n)`-bit numbers, so polylog.

## The no-clamp proof (formalized)

`AKS/Bags/PlaceNoClamp.lean`, `PlaceInv.noClamp`, for parameters with `PlaceOK`
(`3γA² ≥ 1`, `2γνA³ ≥ 1`, `νA ≥ 1`, `A ≥ 2ν`; `seiferasParams` has `0.38·3`, `0.97·2`, `2.55`,
`8.75 ≥ 0.58`); spec form `Uniform.BagPlace.noClamp_spec`. The chained imbalance bounds sketched in
earlier versions of these notes are not needed: induction on the stage, at one bag at a time.

- **Where conditions are needed.** Level `k` is always empty after stage 0 (level `k − 1` has
  fringe `s/2` and sends everything up), and level `l + 1` has the wrong parity, so an active bag
  with nonempty child subtrees has `l + 3 ≤ k`: its old children `C` (level `l + 1`) and the bag
  itself have interior fringes. The leaf cases disappear.
- **Step.** Bag `B` at stage `t + 1` holds `a + b = h_P` registers of its parent's piece (`a`
  below its old subtree) and `f_C + top_C` from each old child, so `s_B = h_P + 2(f_C + top_C)`,
  `A_B = a + f_C`, `M_B = top_C + f_C`, `Z_B = b + top_C`. No clamping at `P` (the induction
  hypothesis) is exactly `0 ≤ a ≤ h_P`. The conditions at `B` then follow from
  `f_B ≤ f_C` (strictly unless both are `0`) and `⌈h_P/2⌉ ≤ f_C`.
- **Sizes.** `f_C ≥ 2 f_B` since `cap(C) = (A/ν)·cap(B)`. And `s_P ≤ cap(P)`
  (`bagCard_le_capacity`) with `f_C = ⌊γA²·cap(P)⌋` and `3γA² ≥ 1` give `s_P ≤ 3 f_C + 2`, so
  `h_P ≤ 2 f_C` once `f_C ≥ 1`.
- **The one exact case:** `f_C = 0` and `h_P = 1`. Then `γ·cap(C) < 1`, so `P`'s own old
  children have fringe `0` (`νA ≥ 1`) and its parent holds at most one register (`2γνA³ ≥ 1`),
  so passes down nothing: `P` owns nothing below its left child's subtree and its two registers
  are its old children's top fringes. Both of `P`'s pieces lie above, `a = 0`, and the conditions
  hold. (This case never occurs for `k ≤ 23`, but the proof needs it.)

`rust/bag-noclamp.rs` checks every step of this on the tables for `k ≤ 23`.

Correction to the earlier imbalance recurrence: for the right child it is
`D' = D − δ − (top_c − f_c) + 2·par`, with `δ = ⌈h/2⌉ − f` (e.g. `h = 1`, all else `0`).

## The counting induction (formalized)

`Uniform.BagPlace.placeCorrect` (`AKS/Uniform/BagPlaceCorrect.lean`), for `PlaceOK p`, `k ≥ 10`,
`t ≤ numStages`. Invariant (`Inv p k t S`, `BagPlaceInv.lean`): every subtree is the interval
`[S b, S b + N(t, l))`, the left child's starting `a` above `S b` and the right child's `a + N(t, l + 1) + m`
above, with `a`, `m` the descent's own counts (`0` for an empty bag). So a bag's own registers are the
interval minus two holes, and `split` hands out rank ranges of that set (`AKS/Bags/SplitRank.lean`).
One stage (`BagPlaceStep*.lean`): a subtree becomes the old one minus the bag's own fringe plus its
parent's piece (`AKS/Bags/SubtreeStage.lean`); levels alternate, so either the bag is active (it loses its
two fringes: new start `S + f`) or its parent is (it gains a piece: new start `S_P + f_P`, plus `h_P + N`
for a right child). The new starts satisfy the recurrence for `A`, `M` at `t + 1` by the no-clamp facts; in
the degenerate cases (an empty bag at an active level with nonempty child subtrees) the no-clamp facts force
`f = A = M = 0`, so nothing special is needed. Checked first in Rust (`rust/bag-substart.rs`: subtree intervals and the start formula
against a simulation, `k = 4 … 13`, no mismatch). After `numStages` stages, levels above
`k − 3` are empty, so the level-`(k − 3)` subtrees are the blocks of 8 (`finishTiles`, `BagPlaceTiles.lean`).
