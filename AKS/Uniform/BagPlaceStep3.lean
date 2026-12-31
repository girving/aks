module
/-
  # The Bag Placement Step: Children's Starts

  The new subtree starts `nextS` satisfy the spec's recurrence at stage `t + 1`: a bag's left
  child's subtree starts `aO (t + 1)` above it, the right child's
  `aO + bagN (t + 1) (l + 1) + mO` above (`nextS_children`). Then `inv_succ`: the invariant
  holds after every stage up to `numStages`, and `inv_stages` gives it at every such stage.
-/

public import AKS.Uniform.BagPlaceStep2

@[expose] public section

namespace Uniform

namespace BagPlace

open SplitRank SubtreeStage PlaceInv

variable {p : Params} {k t : ℕ} {S : Bag k → ℕ}

theorem aO_succ (l x : ℕ) : aO p k (t + 1) (l + 1) x =
    if bagCard p k (t + 1) (l + 1) = 0 then 0 else
      (bagA p k t l (x / 2) + x % 2 * bagM p k t l) - (bagF p k t l + x % 2 * bagH p k t l) +
        bagF p k t (l + 2) := rfl

theorem aO_succ_zero (x : ℕ) : aO p k (t + 1) 0 x =
    if bagCard p k (t + 1) 0 = 0 then 0 else bagF p k t 1 := rfl

theorem mO_succ (l : ℕ) : mO p k (t + 1) l =
    if bagCard p k (t + 1) l = 0 then 0 else bagTop p k t (l + 1) + bagF p k t (l + 1) := rfl

theorem nextS_act (b : Bag k) (hl : b.l ≠ 0) (hpar : (t + b.l) % 2 = 0) :
    nextS p k t S b = S b + bagF p k t b.l := by
  unfold nextS; simp only [hl, hpar, ↓reduceIte]

theorem nextS_zero (b : Bag k) (hl : b.l = 0) : nextS p k t S b = S b := by
  unfold nextS; simp only [hl, ↓reduceIte]

/-- Children of a bag active at stage `t`: both are inactive, and the bag is empty after. -/
theorem nextS_children_act (hk : 10 ≤ k) (b : Bag k) (h : b.l < k)
    (hpar : (t + b.l) % 2 = 0) :
    nextS p k t S (b.left h) = nextS p k t S b + aO p k (t + 1) b.l b.x ∧
      nextS p k t S (b.right h) = nextS p k t S b + aO p k (t + 1) b.l b.x +
        bagN p k (t + 1) (b.l + 1) + mO p k (t + 1) b.l := by
  have hc : bagCard p k (t + 1) b.l = 0 := bagCard_odd_eq_zero p k (by omega) _ _ (by omega)
  have ha : aO p k (t + 1) b.l b.x = 0 := by simp only [aO, hc, ↓reduceIte]
  have hm : mO p k (t + 1) b.l = 0 := by simp only [mO, hc, ↓reduceIte]
  have hL := nextS_inact (p := p) (S := S) (t := t) (b.left h) (by show b.l + 1 ≠ 0; omega)
    (by show (t + (b.l + 1)) % 2 ≠ 0; omega)
  have hR := nextS_inact (p := p) (S := S) (t := t) (b.right h) (by show b.l + 1 ≠ 0; omega)
    (by show (t + (b.l + 1)) % 2 ≠ 0; omega)
  rw [Bag.left_parent_eq, Bag.left_x_mod] at hL
  rw [Bag.right_parent_eq, show (b.right h).x % 2 = 1 from by show (2 * b.x + 1) % 2 = 1; omega]
    at hR
  simp only [show ¬(0 = 1) from by omega, ↓reduceIte, Nat.add_zero] at hL
  simp only [↓reduceIte] at hR
  have hb : nextS p k t S b = S b + bagF p k t b.l := by
    by_cases hl : b.l = 0
    · rw [nextS_zero b hl, hl]; simp only [bagF, fringe, ↓reduceIte, Nat.add_zero]
    · exact nextS_act b hl hpar
  have hNs := bagN_succ (p := p) (by omega) t (k - (b.l + 1)) (b.l + 1) rfl (by omega) h
  have hc1 : bagCard p k t (b.l + 1) = 0 := bagCard_odd_eq_zero p k (by omega) _ _ (by omega)
  rw [hc1, splitParentCard_zero_left, Nat.add_zero, Nat.add_sub_cancel] at hNs
  rw [ha, hm, hb, hL, hR, show (b.right h).l = b.l + 1 from rfl, hNs]
  constructor <;> omega

/-- Facts at the children's level for a bag inactive at stage `t`. -/
theorem child_level (hp : PlaceOK p) (hk : 10 ≤ k) (ht : t ≤ numStages p k) (b : Bag k)
    (h : b.l < k) (hpar : (t + b.l) % 2 ≠ 0) :
    bagN p k (t + 1) (b.l + 1) + (bagCard p k t (b.l + 1) -
        2 * (bagCard p k t (b.l + 1) / 2 - bagF p k t (b.l + 1))) = bagN p k t (b.l + 1) ∧
      bagN p k t (b.l + 1) = bagCard p k t (b.l + 1) + 2 * bagN p k t (b.l + 1 + 1) ∧
      (bagN p k t (b.l + 1 + 1) ≠ 0 → bagF p k t (b.l + 1) ≤ bagCard p k t (b.l + 1) / 2) := by
  have hcb : bagCard p k t b.l = 0 := bagCard_odd_eq_zero p k (by omega) t _ hpar
  have hNs := bagN_succ (p := p) (by omega) t (k - (b.l + 1)) (b.l + 1) rfl (by omega) h
  simp only [Nat.add_sub_cancel, bagH, hcb, Nat.zero_div, Nat.zero_sub, Nat.add_zero,
    splitParentCard] at hNs
  refine ⟨hNs, bagN_of_le p k h, fun hN ↦ ?_⟩
  obtain ⟨-, -, h1, h2, -⟩ := act_facts hp hk ht (l := b.l + 1) (by omega) hN 0
  omega

/-- The children of a bag inactive at stage `t` start where the stage-`t + 1` spec says. -/
theorem nextS_children_inact (hI : Inv p k t S) (hp : PlaceOK p) (hk : 10 ≤ k)
    (ht : t ≤ numStages p k) (b : Bag k) (h : b.l < k) (hpar : (t + b.l) % 2 ≠ 0)
    (hN1 : bagN p k (t + 1) (b.l + 1) ≠ 0) :
    nextS p k t S (b.left h) = nextS p k t S b + aO p k (t + 1) b.l b.x ∧
      nextS p k t S (b.right h) = nextS p k t S b + aO p k (t + 1) b.l b.x +
        bagN p k (t + 1) (b.l + 1) + mO p k (t + 1) b.l := by
  have hcb : bagCard p k t b.l = 0 := bagCard_odd_eq_zero p k (by omega) t _ hpar
  obtain ⟨hNs, hNL, hLf⟩ := child_level hp hk ht b h hpar
  have hNt : bagN p k t (b.l + 1) ≠ 0 := by omega
  have hL := nextS_act (p := p) (S := S) (t := t) (b.left h) (by show b.l + 1 ≠ 0; omega)
    (by show (t + (b.l + 1)) % 2 = 0; omega)
  have hR := nextS_act (p := p) (S := S) (t := t) (b.right h) (by show b.l + 1 ≠ 0; omega)
    (by show (t + (b.l + 1)) % 2 = 0; omega)
  have haO : aO p k t b.l b.x = 0 := by simp only [aO, hcb, ↓reduceIte]
  have hmO : mO p k t b.l = 0 := by simp only [mO, hcb, ↓reduceIte]
  have hSL := hI.left b h hNt
  have hSR := hI.right b h hNt
  rw [haO, Nat.add_zero] at hSL
  rw [haO, hmO, Nat.add_zero, Nat.add_zero] at hSR
  rw [hL, hR, hSL, hSR, show (b.left h).l = b.l + 1 from rfl,
    show (b.right h).l = b.l + 1 from rfl, mO_succ]
  simp only [bagTop, bagH]
  by_cases hl : b.l = 0
  · have ha : aO p k (t + 1) b.l b.x =
        if bagCard p k (t + 1) b.l = 0 then 0 else bagF p k t (b.l + 1) := by rw [hl]; rfl
    have hc : bagCard p k (t + 1) b.l = 2 * splitParentCard (bagCard p k t (b.l + 1))
        (bagF p k t (b.l + 1)) := by rw [hl]; exact bagCard_succ_zero t (by omega)
    unfold splitParentCard at hc
    have := Arith.child_root (S := S b) hc hNL hNs hLf hN1
    rw [nextS_zero b hl, ha]
    by_cases hc0 : bagCard p k (t + 1) b.l = 0
    · simp only [hc0, ↓reduceIte] at this ⊢; omega
    · simp only [hc0, ↓reduceIte] at this ⊢; omega
  · have hPl := parent_l_succ b hl
    have hPk : b.parent.l < k := by omega
    have hPpar : (t + b.parent.l) % 2 = 0 := by omega
    have hNP : bagN p k t (b.parent.l + 1) ≠ 0 := by
      rw [hPl, bagN_of_le p k b.hl]; omega
    obtain ⟨hA, hM, h1, h2, h3, h4, h5⟩ := act_facts hp hk ht hPpar hNP (b.x / 2)
    have hA' : aO p k t b.parent.l b.parent.x = bagA p k t b.parent.l (b.x / 2) := hA
    have ha : aO p k (t + 1) b.l b.x = if bagCard p k (t + 1) b.l = 0 then 0 else
        (bagA p k t b.parent.l (b.x / 2) + b.x % 2 * bagM p k t b.parent.l) -
          (bagF p k t b.parent.l + b.x % 2 * bagH p k t b.parent.l) + bagF p k t (b.l + 1) := by
      rw [← hPl]; exact aO_succ _ _
    have hc : bagCard p k (t + 1) b.l = bagH p k t b.parent.l +
        2 * splitParentCard (bagCard p k t (b.l + 1)) (bagF p k t (b.l + 1)) := by
      rw [← hPl]; exact bagCard_succ_succ t _ (by omega)
    unfold splitParentCard bagH at hc
    rw [nextS_inact b hl hpar, ha, ← hPl]
    unfold bagH
    rcases Nat.mod_two_eq_zero_or_one b.x with hx | hx
    · have hS := hI.left b.parent hPk hNP
      rw [Bag.parent_left_eq b (by omega) hx hPk, hA'] at hS
      have := Arith.child_even (SP := S b.parent) h1 h2 hc hNL hNs hLf hN1
      rw [hS, hx]
      simp only [show ¬(0 = 1) from by omega, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      rw [hPl]
      by_cases hc0 : bagCard p k (t + 1) b.l = 0
      · simp only [hc0, ↓reduceIte] at this ⊢; omega
      · simp only [hc0, ↓reduceIte] at this ⊢; omega
    · have hS := hI.right b.parent hPk hNP
      rw [Bag.parent_right_eq b (by omega) (by omega) hPk, hA', hM] at hS
      have := Arith.child_odd (SP := S b.parent) (N := bagN p k t (b.parent.l + 1))
        h1 h2 h3 h4 h5 hc hNL hNs hLf hN1
      rw [hS, hx]
      simp only [↓reduceIte, Nat.one_mul]
      rw [hPl] at this ⊢
      by_cases hc0 : bagCard p k (t + 1) b.l = 0
      · simp only [hc0, ↓reduceIte] at this ⊢; omega
      · simp only [hc0, ↓reduceIte] at this ⊢; omega

/-- **The invariant across a stage.** -/
theorem inv_succ (hp : PlaceOK p) (hk : 10 ≤ k) (ht : t ≤ numStages p k) (hI : Inv p k t S) :
    Inv p k (t + 1) (nextS p k t S) where
  root := by rw [nextS_zero _ rfl]; exact hI.root
  all w := by
    have h1 := subIv_root hI (by omega) (Bag.root k) rfl w
    have h2 := hI.sub (Bag.root k) w
    rw [nextS_zero _ rfl, hI.root, show (Bag.root k).l = 0 from rfl,
      bagN_succ_zero (by omega)] at h1
    rw [hI.root] at h2
    exact (inN_iff w).mp (h1.mpr (h2.mp ((inN_iff w).mpr (hI.all w))))
  sub b := by
    by_cases hl : b.l = 0
    · exact subIv_root hI (by omega) b hl
    · by_cases hpar : (t + b.l) % 2 = 0
      · exact subIv_act hI hp hk ht b hl hpar
      · exact subIv_inact hI hp hk ht b hl hpar
  left b h hN := by
    by_cases hpar : (t + b.l) % 2 = 0
    · exact (nextS_children_act hk b h hpar).1
    · exact (nextS_children_inact hI hp hk ht b h hpar hN).1
  right b h hN := by
    by_cases hpar : (t + b.l) % 2 = 0
    · exact (nextS_children_act hk b h hpar).2
    · exact (nextS_children_inact hI hp hk ht b h hpar hN).2

variable (p k) in
/-- The subtree starts after `t` stages. -/
def subStartB : ℕ → Bag k → ℕ
  | 0 => fun _ ↦ 0
  | t + 1 => nextS p k t (subStartB t)

/-- **The placement invariant** after every stage up to `numStages`. -/
theorem inv_stages (hp : PlaceOK p) (hk : 10 ≤ k) :
    ∀ t, t ≤ numStages p k → Inv p k t (subStartB p k t)
  | 0, _ => inv_zero
  | t + 1, ht => inv_succ hp hk (by omega) (inv_stages hp hk t (by omega))

end BagPlace

end Uniform

end
