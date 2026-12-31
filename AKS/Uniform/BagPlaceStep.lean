module
/-
  # The Bag Placement Step: Subtree Intervals

  One stage keeps every subtree an interval (`subIv_succ`). The new start `nextS t S b`:
  - the root keeps its start;
  - a bag at an active level (`t + l` even) loses its bottom fringe: `S b + F`;
  - a bag at an inactive level gains its parent `P`'s piece: `S P + F_P` for a left child,
    `S P + F_P + H_P + bagN t l` for a right one.
  The subtree after the stage is the old one minus the bag's fringe plus its parent's piece
  (`SubtreeStage.mem_subregs_stageRegs`), the split is read off the three own intervals
  (`SplitRank.Own.inN_toParent` etc.), and the intervals are combined in `BagPlaceArith.lean`,
  using the no-clamp invariant at the active level.
-/

public import AKS.Uniform.BagPlaceInv
public import AKS.Uniform.BagPlaceArith

@[expose] public section

namespace Uniform

namespace BagPlace

open SplitRank SubtreeStage PlaceInv

variable (p : Params) (k : ℕ)

/-- The splits of stage `t`. -/
def splitAt (t : ℕ) (c : Bag k) : BagSplit k :=
  split ((stages p k t).value.regs c) (bagF p k t c.l)

/-- Subtree starts after stage `t`, from those before. -/
def nextS (t : ℕ) (S : Bag k → ℕ) (b : Bag k) : ℕ :=
  if b.l = 0 then S b
  else if (t + b.l) % 2 = 0 then S b + bagF p k t b.l
  else S b.parent + bagF p k t (b.l - 1) +
    (if b.x % 2 = 1 then bagH p k t (b.l - 1) + bagN p k t b.l else 0)

variable {p k}

theorem stages_succ_regs' (t : ℕ) (b : Bag k) :
    (stages p k (t + 1)).value.regs b = stageRegs (splitAt p k t) b := by
  rw [SubtreeStage.stages_succ_regs]
  congr 1
  funext c
  simp only [splitAt, bagF, bagCard_eq_card]

theorem inN_of_lt {R : Finset (Fin (2 ^ k))} {w : ℕ} (hw : w < 2 ^ k) :
    InN R w ↔ (⟨w, hw⟩ : Fin (2 ^ k)) ∈ R :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hw, h⟩⟩

/-- **Subtrees across a stage**, for the bag tree. -/
theorem inN_subregs_succ (hk : 1 ≤ k) (t : ℕ) (b : Bag k) (w : ℕ) :
    InN (subregs (stages p k (t + 1)).value b) w ↔
      (InN (subregs (stages p k t).value b) w ∧ ¬InN (splitAt p k t b).toParent w) ∨
        InN (fromParent (splitAt p k t) b) w := by
  by_cases hw : w < 2 ^ k
  · have h := mem_subregs_stageRegs (stages p k t).value (stages p k (t + 1)).value
      (fun c ↦ bagF p k t c.l) (stages_succ_regs' t) (fun c hc ↦ by
        rw [bagCard_eq_card]
        simp only [bagF, fringe, show ¬(c.l = 0) from by omega,
          show k ≤ c.l + 1 from by omega, ite_false, ite_true, le_refl])
      _ b rfl ⟨w, hw⟩
    simp only [inN_of_lt hw]
    exact h
  · have hf : ∀ R : Finset (Fin (2 ^ k)), ¬InN R w := fun _ h ↦ hw h.1
    simp only [hf, false_and, or_false]

theorem not_inN_of_card {t : ℕ} {c : Bag k} (hc : bagCard p k t c.l = 0) (w : ℕ) :
    ¬InN ((stages p k t).value.regs c) w := by
  rintro ⟨hw, hm⟩
  rw [← bagCard_eq_card, Finset.card_eq_zero] at hc
  rw [hc] at hm
  exact Finset.notMem_empty _ hm

theorem not_inN_fromParent {t : ℕ} {b : Bag k} (hl : b.l ≠ 0) (hc : bagCard p k t (b.l - 1) = 0)
    (w : ℕ) : ¬InN (fromParent (splitAt p k t) b) w := by
  have h := not_inN_of_card (c := b.parent) hc w
  unfold fromParent splitAt
  simp only [hl, ↓reduceIte]
  split
  · exact fun ⟨hw, hm⟩ ↦ h ⟨hw, split_toLeft_subset _ _ hm⟩
  · exact fun ⟨hw, hm⟩ ↦ h ⟨hw, split_toRight_subset _ _ hm⟩

/-! **A bag's own registers, normalized** -/

section own

variable {t : ℕ} {S : Bag k → ℕ} (hI : Inv p k t S) (c : Bag k)
include hI

omit hI in
theorem card_regs : ((stages p k t).value.regs c).card =
    bagN p k t c.l - 2 * bagN p k t (c.l + 1) := by
  rw [bagCard_eq_card, card_eq_bagN c.hl]

theorem regs_own_kids (hp : PlaceOK p) (hk : 10 ≤ k) (ht : t ≤ numStages p k)
    (hpar : (t + c.l) % 2 = 0) (hN : bagN p k t (c.l + 1) ≠ 0) (w : ℕ) :
    InN ((stages p k t).value.regs c) w ↔ Own (S c) (bagA p k t c.l c.x) (bagM p k t c.l)
      (bagN p k t (c.l + 1)) (bagN p k t c.l) w := by
  obtain ⟨h1, h2, -⟩ := act_facts hp hk ht hpar hN c.x
  rw [inN_regs_iff hI, h1, h2]

omit hI in
theorem kids_bound (hp : PlaceOK p) (hk : 10 ≤ k) (ht : t ≤ numStages p k)
    (hpar : (t + c.l) % 2 = 0) (hN : bagN p k t (c.l + 1) ≠ 0) :
    bagA p k t c.l c.x + bagM p k t c.l + 2 * bagN p k t (c.l + 1) ≤ bagN p k t c.l := by
  obtain ⟨-, -, -, -, h, -⟩ := act_facts hp hk ht hpar hN c.x
  have := card_eq_bagN (p := p) (t := t) c.hl
  have := bagN_of_le p k (t := t) c.hl
  omega

theorem regs_own_nokids (hN : bagN p k t (c.l + 1) = 0) (w : ℕ) :
    InN ((stages p k t).value.regs c) w ↔ Own (S c) 0 0 0 (bagN p k t c.l) w := by
  rw [inN_regs_iff hI, hN]
  unfold Own
  omega

end own

/-! **The three cases** -/

section cases

variable {t : ℕ} {S : Bag k → ℕ} (hI : Inv p k t S)
include hI

theorem subIv_root (hk : 2 ≤ k) (b : Bag k) (hl : b.l = 0) :
    SubIv p k (t + 1) (nextS p k t S) b := by
  intro w
  rw [inN_subregs_succ (by omega)]
  have hfp : fromParent (splitAt p k t) b = (splitAt p k t b).toParent := by
    unfold fromParent; simp only [hl, ↓reduceIte]
  have hns : nextS p k t S b = S b := by unfold nextS; simp only [hl, ↓reduceIte]
  rw [hfp, hns, hl, bagN_succ_zero hk, ← hl, ← hI.sub b w]
  have hsub : InN (splitAt p k t b).toParent w → InN (subregs (stages p k t).value b) w :=
    fun ⟨hw, hm⟩ ↦ ⟨hw, regs_subset_subregs _ _ (split_toParent_subset _ _ hm)⟩
  tauto

theorem subIv_act (hp : PlaceOK p) (hk : 10 ≤ k) (ht : t ≤ numStages p k) (b : Bag k)
    (hl : b.l ≠ 0) (hpar : (t + b.l) % 2 = 0) : SubIv p k (t + 1) (nextS p k t S) b := by
  intro w
  have hc0 : bagCard p k t (b.l - 1) = 0 := bagCard_odd_eq_zero p k (by omega) t _ (by omega)
  rw [inN_subregs_succ (by omega)]
  simp only [not_inN_fromParent hl hc0 w, or_false]
  have hns : nextS p k t S b = S b + bagF p k t b.l := by
    unfold nextS
    simp only [hl, hpar, ↓reduceIte]
  have hNs := bagN_succ (p := p) (by omega) t (k - b.l) b.l rfl (by omega) b.hl
  have hH : bagH p k t (b.l - 1) = 0 := by simp only [bagH, hc0, Nat.zero_div, Nat.zero_sub]
  rw [hH] at hNs
  unfold splitParentCard at hNs
  rw [hns, hI.sub b w]
  simp only [splitAt]
  by_cases hN : bagN p k t (b.l + 1) = 0
  · have hc := card_regs (p := p) (t := t) b
    rw [hN] at hc
    rw [Own.inN_toParent (by omega) hc (regs_own_nokids hI b hN)]
    have hs := card_eq_bagN (p := p) (t := t) b.hl
    rw [hN] at hs
    exact Arith.act_nokids (by omega)
  · rw [Own.inN_toParent (kids_bound b hp hk ht hpar hN) (card_regs b)
      (regs_own_kids hI b hp hk ht hpar hN)]
    obtain ⟨-, -, h1, h2, h3, h4, -⟩ := act_facts hp hk ht hpar hN b.x
    have hs := bagN_of_le p k (t := t) b.hl
    exact Arith.act_kids (s := bagCard p k t b.l) hs h1 h2 h3 h4 (by omega)

end cases

end BagPlace

end Uniform

end
