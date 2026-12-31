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

## What a proof needs

Induction on the stage, carrying facts 2 and 3 and the no-clamp conditions in 4. Given the conditions at
stage `t − 1`, the split of each bag moves whole sub-intervals, so 2, 3 and the recurrence at stage `t`
follow by counting. The conditions themselves are the mathematical content:

- **Child side** (`f ≤ A`, `top ≤ Z`): `A_B ≥ f` of `B`'s children one stage earlier, and fringes grow by
  the factor `A/ν ≈ 30` per level down and stage back, so this needs only crude bounds (plus care for
  tiny and odd bags).
- **Parent side** (`A ≤ ⌊s/2⌋`, `Z ≤ ⌈s/2⌉`). Write `D` for the imbalance (piece below minus piece
  above) of the piece a bag receives from its parent. The parent-side conditions are
  `−(2 f_c + par) ≤ D ≤ 2 top_c − par`, where `f_c`, `top_c` are the children's fringes and `par` is the
  piece size's parity, so `|D| ≤ 2 f_c − 1` suffices. Counting exactly, with `δ = ⌈h_P/2⌉ − f_B`:
  - `D' = D + δ − (top_c − f_c)` for the left child;
  - `D' = D − δ − (top_c − f_c) + par` for the right child;
  - `D = 0` at the root's children and below any empty bag.
  So `|D|` is at most the sum over the bag's nonempty ancestors of `|δ| + 1`.

  Measured for `k ≤ 20`: the true `|D|` uses at most 18% of the room `2 f_c − 1`. The crude ancestor
  sum uses at most 30% of the room whenever the room is at least 40. It exceeds the room only for tiny
  bags (room 1 to 20, sizes about 4), where the `+1` rounding terms dominate even though `D = 0` there.

  For the proof, take the inductive bound `|D| ≤ β·f_c` for bags whose `f_c` is at least some `F₀`.
  In units of the parent's capacity `cap_P = cap(t − 2, l − 2)`:
  - `f_c' = γ·ν²A³·cap_P ≈ 0.281·cap_P`;
  - `|δ| ≤ cap_P/4 ≈ 0.89·f_c'`, using only `s ≤ cap` (`bagCard_le_capacity`);
  - the previous bound is `β·f_c` one level up, which is `β·f_c'/(ν·A) ≈ β·f_c'/2.55`.

  So `|D'| ≤ (β/2.55 + 0.89)·f_c' + O(1)`, which closes for `1.45 < β < 2` once `f_c'` is large
  enough to absorb the `+1` and floor terms. For example, `β = 1.7` needs roughly `f_c' ≥ 15`. So the
  crude per-step bound is enough after all, as long as it is used inductively rather than summed with
  the `+1`s.

  **Resets.** `D` restarts at 0 below any ancestor that passes down an empty piece. So the sum only
  runs back to the nearest ancestor with `h = 0`, and the `+1` can be the exact parity term
  `max(top_c − f_c, h_P mod 2)`. With those two changes, the crude bound held for every bag for
  `k ≤ 20`, small bags included, using at most 18% of the room `2 f_c − 1`. So the small case reduces
  to showing that pieces empty out (`h = 0`) high enough up the tree when the fringe is small.

  Small bags (`f_c' < F₀`, so `cap_P < 4·F₀`) are left. There, `cap < 202` gives `f = 0` for the
  parent and grandparent, and the dynamics are plain halving with parity terms. They need an exact
  argument (`D = 0` was observed throughout). This is the remaining open part.

  **Chain lengths** (`rust/bag-subtree.rs`, `k = 12, 16, 20`). For each bag with children,
  the number of terms in the crude sum after resets, and the largest crude bound, by `f_c`:

  | `f_c` | max terms | max crude bound | room `2f_c − 1` |
  |---|---|---|---|
  | 1–5 | ≤ 1 | 0 | ≥ 1 |
  | 6–15 | ≤ 2 | 2 | ≥ 11 |
  | 20–31 | ≤ 3 | 8 | ≥ 39 |
  | ≥ 40 | ≤ 6 | 4157 (at `k = 20`) | ≥ 79, ratio ≤ 0.182 |

  Reading: each term steps back one stage and up one level, where capacity, and so the fringe,
  is smaller by `(182·35)/(625·4) ≈ 2.55`. So a chain of `j` terms needs `f_c ≳ 2.55^{j−1}`,
  and with each step's term at most `0.89 f + 1` (bag size ≤ capacity, plus parity) the sum is at
  most `0.89 · (2.55/1.55) f_c + j ≈ 1.46 f_c + log_{2.55} f_c + 1`. That fits in `2 f_c − 1`
  once `f_c ≳ 10`. Below that the fringe floors dominate and the chains have at most 2 terms in
  the data, so the remaining work is: (a) prove fringes shrink by a factor near 2.55 per chain
  step, floors included; (b) handle `f_c < 10` with an exact small-case argument.
