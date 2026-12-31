module
/-
  # The Bag Placement Oracle: Specification

  After `t` stages of the bag tree (`AKS/Bags/Network.lean`: `stages`), which bag holds wire `w`,
  and what is `w`'s rank among that bag's registers? `docs/bag-placement.md` describes the
  answer: every bag's subtree holds an interval of wires, and a bag owns `A` registers below its
  left child's subtree and `M` between its children's subtrees. `A` and `M` follow a one-stage
  recurrence in the sizes `bagCard` and fringes `fringe` alone, so a descent from the root finds
  the bag with `O(log n)` arithmetic steps.

  This file defines that answer, `placeSpec p k t w = (level, index, rank)`, purely from the
  recurrence, mirroring the reference implementation in `rust/bag-subtree.rs` (the `a_of`
  function and the oracle `loop`), stage indexing included: `bagF u l`, `bagH u l`, `bagTop u l`
  are the fringe, child part and top part of the split of a bag at level `l` in stage `u`
  (applied to the placement after `u` stages).

  - `bagM t l = bagTop (t - 1) (l + 1) + bagF (t - 1) (l + 1)`;
  - `bagA t 0 x = bagF (t - 1) 1`, and `bagA t (l + 1) x = aStep (t - 1) l (x % 2) (bagA (t - 1) l (x / 2))`
    with `aStep v l b a = (a + b · bagM v l) - (bagF v l + b · bagH v l) + bagF v (l + 2)`: the
    Rust `A_P + [x odd]·(M_P − h_P) − f_P + f_C` with natural (truncating) subtraction, equal
    whenever the integer value is nonnegative;
  - `bagN t l = bagCard t l + 2 · bagN t (l + 1)`, `0` above level `k`: subtree sizes;
  - `descStep`: one step of the descent, `placeSpec`: `k + 1` steps from the root.

  `rust/bag-place-spec.rs` mirrors these definitions literally (exact fringe floors, truncating
  subtraction) and checks them against a simulation of the bag tree with `seiferasParams`: for
  `k = 4 … 16` and every stage up to two past convergence, every wire is placed right.

  `PlaceCorrect p k t` is the statement linking the spec to the actual placement, proved from the
  no-clamp invariant of `docs/bag-placement.md` in `BagPlaceCorrect.lean` (`placeCorrect`). The programs computing
  `placeSpec` are in `BagPlaceProg.lean`.
-/

public import AKS.Bags.Sizes

@[expose] public section

namespace Uniform

namespace BagPlace

variable (p : Params) (k : ℕ)

/-- The fringe of the split of a level-`l` bag in stage `u`. -/
def bagF (u l : ℕ) : ℕ := fringe p k u l (bagCard p k u l)

/-- The registers sent to each child by the split of a level-`l` bag in stage `u`. -/
def bagH (u l : ℕ) : ℕ := bagCard p k u l / 2 - bagF p k u l

/-- The registers sent up from the top of a level-`l` bag by the split in stage `u`. -/
def bagTop (u l : ℕ) : ℕ := bagCard p k u l - bagF p k u l - 2 * bagH p k u l

/-- The registers a level-`l` bag owns between its children's subtrees, after `t ≥ 1` stages. -/
def bagM (t l : ℕ) : ℕ := bagTop p k (t - 1) (l + 1) + bagF p k (t - 1) (l + 1)

/-- One step of the recurrence for `A`: from the parent's `a` in stage `v` at level `l`, and the
    bit `b` saying whether the child is the right one. -/
def aStep (v l b a : ℕ) : ℕ :=
  (a + b * bagM p k v l) - (bagF p k v l + b * bagH p k v l) + bagF p k v (l + 2)

/-- The registers bag `(l, x)` owns below its left child's subtree, after `u` stages. -/
def bagA : ℕ → ℕ → ℕ → ℕ
  | u, 0, _ => bagF p k (u - 1) 1
  | u, l + 1, x => aStep p k (u - 1) l (x % 2) (bagA (u - 1) l (x / 2))

/-- Subtree sizes: the registers in a level-`l` bag and all its descendants, after `t` stages. -/
def bagN (t l : ℕ) : ℕ :=
  if k < l then 0 else bagCard p k t l + 2 * bagN t (l + 1)
termination_by k + 1 - l

/-- The state of the descent: the current bag `(cl, cx)`, the start `st` of its subtree's
    interval (or, once `done`, the start of the registers below `w` in the bag), and whether the
    bag holding `w` is found. -/
structure DState where
  cl : ℕ
  cx : ℕ
  st : ℕ
  done : Bool

/-- The move of the descent at a nonempty subtree: with `L` the size of each child's subtree and
    `a`, `m` the bag's own registers below and between them, the offset `r = w - st` is in one of
    five ranges: own register, left subtree, own register, right subtree, own register. -/
def descMove (w L a m : ℕ) (s : DState) : DState :=
  let r := w - s.st
  if r < a then { s with done := true }
  else if r < a + L then ⟨s.cl + 1, 2 * s.cx, s.st + a, false⟩
  else if r < a + L + m then ⟨s.cl, s.cx, s.st + L, true⟩
  else if r < a + 2 * L + m then ⟨s.cl + 1, 2 * s.cx + 1, s.st + (a + L + m), false⟩
  else ⟨s.cl, s.cx, s.st + 2 * L, true⟩

/-- One step of the descent for wire `w` after `t` stages (the oracle `loop` of
    `rust/bag-subtree.rs`): stop if the children's subtrees are empty, otherwise `descMove` with
    `a = A`, `m = M` (`0` for an empty bag). -/
def descStep (t w : ℕ) (s : DState) : DState :=
  if s.done then s else
  if bagN p k t (s.cl + 1) = 0 then { s with done := true } else
  descMove w (bagN p k t (s.cl + 1))
    (if bagCard p k t s.cl = 0 then 0 else bagA p k t s.cl s.cx)
    (if bagCard p k t s.cl = 0 then 0 else bagM p k t s.cl) s

/-- The descent's start: the root, subtree interval starting at `0`. -/
def DState.init : DState := ⟨0, 0, 0, false⟩

/-- The descent after `k + 1` steps (enough: each step either stops or goes one level down, and
    it stops at level `k`, where `bagN t (k + 1) = 0`). -/
def descend (t w : ℕ) : DState := (descStep p k t w)^[k + 1] DState.init

/-- The placement oracle: wire `w`'s bag `(level, index)` after `t` stages, and its rank among
    that bag's registers. -/
def placeSpec (t w : ℕ) : ℕ × ℕ × ℕ :=
  let s := descend p k t w
  (s.cl, s.cx, w - s.st)

/-- The statement linking the spec to the bag tree: after `t` stages, every wire `w` lies in a
    bag `b` with `placeSpec p k t w = (b.l, b.x, rank)`, the rank being the number of the bag's
    registers below `w` (equivalently `(pl.regs b).orderEmbOfFin rfl ⟨rank, _⟩ = w`). Proved in
    `BagPlaceCorrect.lean` (`placeCorrect`). -/
def PlaceCorrect (t : ℕ) : Prop :=
  ∀ w : Fin (2 ^ k), ∃ b : Bag k, w ∈ (stages p k t).value.regs b ∧
    placeSpec p k t w = (b.l, b.x, (((stages p k t).value.regs b).filter (· < w)).card)

/-! **Basic facts** -/

theorem bagN_eq (t l : ℕ) :
    bagN p k t l = if k < l then 0 else bagCard p k t l + 2 * bagN p k t (l + 1) := by
  rw [bagN]

theorem bagN_of_lt {t l : ℕ} (h : k < l) : bagN p k t l = 0 := by
  rw [bagN_eq, ite_eq_left h]

theorem bagN_of_le {t l : ℕ} (h : l ≤ k) :
    bagN p k t l = bagCard p k t l + 2 * bagN p k t (l + 1) := by
  rw [bagN_eq, ite_eq_right (show ¬k < l by omega)]

theorem bagA_succ (u l x : ℕ) :
    bagA p k u (l + 1) x = aStep p k (u - 1) l (x % 2) (bagA p k (u - 1) l (x / 2)) := rfl

theorem bagA_zero (u x : ℕ) : bagA p k u 0 x = bagF p k (u - 1) 1 := rfl

/-! **Bounds**, for parameters with `A ≤ 16` (as `seiferasParams`, `A = 35/4`) -/

variable {p k}

theorem bagCard_le_pow (t l : ℕ) : bagCard p k t l ≤ 2 ^ k :=
  (bagCard_le_bagSize p k t l).trans (Nat.div_le_self _ _)

theorem fringe_interior_le (hA : p.A ≤ 16) {t l : ℕ} (hl : l ≤ k) :
    ⌊p.γ * capacity p k t l⌋₊ ≤ 2 ^ (5 * k) := by
  apply Nat.floor_le_of_le
  unfold capacity
  have hγ1 : p.γ ≤ 1 := p.hγ_half.trans (by norm_num)
  have hν : p.ν ^ t ≤ 1 := pow_le_one₀ p.hν_pos.le p.hν_lt.le
  have hA0 : 0 ≤ p.A := by linarith [p.hA]
  have hAl : p.A ^ l ≤ 16 ^ k :=
    (pow_le_pow_left₀ hA0 hA l).trans (pow_le_pow_right₀ (by norm_num) hl)
  have hγ0 := p.hγ_pos.le
  have hν0 : 0 ≤ p.ν ^ t := pow_nonneg p.hν_pos.le t
  have hAl0 : 0 ≤ p.A ^ l := pow_nonneg hA0 l
  push_cast
  calc p.γ * ((2 : ℚ) ^ k * p.ν ^ t * p.A ^ l) ≤ 1 * ((2 : ℚ) ^ k * 1 * 16 ^ k) := by gcongr
    _ = 2 ^ (5 * k) := by rw [show 5 * k = k + 4 * k by ring, pow_add, pow_mul]; norm_num

theorem bagF_le (hA : p.A ≤ 16) (u l : ℕ) : bagF p k u l ≤ 2 ^ (5 * k) := by
  have h1 : 2 ^ k ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := bagCard_le_pow (p := p) (k := k) u l
  unfold bagF fringe
  by_cases h0 : l = 0
  · simp only [h0, ↓reduceIte]; omega
  · by_cases hk : k ≤ l + 1
    · simp only [h0, hk, ↓reduceIte]; omega
    · simp only [h0, hk, ↓reduceIte]; exact fringe_interior_le hA (by omega)

theorem bagH_le (u l : ℕ) : bagH p k u l ≤ 2 ^ k :=
  (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (bagCard_le_pow u l))

theorem bagTop_le (u l : ℕ) : bagTop p k u l ≤ 2 ^ k :=
  (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (bagCard_le_pow u l))

theorem bagM_le (hA : p.A ≤ 16) (t l : ℕ) : bagM p k t l ≤ 2 ^ k + 2 ^ (5 * k) :=
  Nat.add_le_add (bagTop_le _ _) (bagF_le hA _ _)

theorem aStep_le (hA : p.A ≤ 16) (v l : ℕ) {b : ℕ} (hb : b ≤ 1) (a : ℕ) :
    aStep p k v l b a ≤ a + (2 ^ k + 2 * 2 ^ (5 * k)) := by
  have h1 : b * bagM p k v l ≤ bagM p k v l := (Nat.mul_le_mul_right _ hb).trans (one_mul _).le
  have h2 := bagM_le (k := k) hA v l
  have h3 := bagF_le (k := k) hA v (l + 2)
  unfold aStep
  have := Nat.sub_le (a + b * bagM p k v l) (bagF p k v l + b * bagH p k v l)
  omega

theorem bagA_le (hA : p.A ≤ 16) : ∀ u l x, bagA p k u l x ≤ (l + 1) * (2 ^ k + 2 * 2 ^ (5 * k))
  | u, 0, x => by
    rw [bagA_zero, zero_add, one_mul]; have := bagF_le hA (k := k) (u - 1) 1
    have := Nat.zero_le (2 ^ k); omega
  | u, l + 1, x => by
    rw [bagA_succ]
    have h1 := aStep_le (p := p) (k := k) hA (u - 1) l (b := x % 2) (by omega) (bagA p k (u - 1) l (x / 2))
    have h2 := bagA_le hA (u - 1) l (x / 2)
    rw [Nat.add_mul (l + 1), one_mul]
    omega

theorem bagN_add_le (t : ℕ) : ∀ d l, k + 1 - l = d → bagN p k t l + 2 ^ k ≤ 2 ^ d * 2 ^ k
  | 0, l, h => by rw [bagN_of_lt p k (by omega)]; omega
  | d + 1, l, h => by
    rw [bagN_of_le p k (by omega)]
    have h1 := bagN_add_le t d (l + 1) (by omega)
    have h2 := bagCard_le_pow (p := p) (k := k) t l
    rw [pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k), ← Nat.mul_assoc]
    omega

theorem bagN_lt (t l : ℕ) : bagN p k t l < 2 ^ (2 * k + 1) := by
  have h := bagN_add_le (p := p) (k := k) t (k + 1 - l) l rfl
  have h2 : 2 ^ (k + 1 - l) * 2 ^ k ≤ 2 ^ (2 * k + 1) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have := Nat.one_le_two_pow (n := k)
  omega

theorem seiferasParams_A_le : seiferasParams.A ≤ 16 := by
  simp only [seiferasParams]; norm_num

end BagPlace

end Uniform

end
