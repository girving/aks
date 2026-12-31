module
/-
  # Counting Labels in the Run Merger

  The run merger places slot `i 2^a + j` at row `i + D j` (`slotRow`). For a threshold `t < R`,
  `runCount D t i` counts the rows `≤ t` of run `i`, so the slots of run `i` with label `> t`
  are those at positions `≥ runCount D t i` (`slotRow_gt_iff`). `zeros D t i₀ i₁` sums the counts
  of runs `[i₀, i₁)`, with a closed form for programs (`zeros_eq`).
-/

public import AKS.Halver.BlockMerge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace Uniform

/-- The rows `≤ t` of run `i`: `#{j : i + D j ≤ t}` for `i < D`, and none for `i ≥ D`. -/
def runCount (D t i : ℕ) : ℕ := if i < D then (t + 1) / D + (if i < (t + 1) % D then 1 else 0) else 0

theorem runCount_le_iff {D t i j : ℕ} (hi : i < D) : runCount D t i ≤ j ↔ t < i + D * j := by
  unfold runCount
  simp only [hi, ↓reduceIte]
  have hdm := Nat.div_add_mod (t + 1) D
  have hB := Nat.mod_lt (t + 1) (Nat.zero_lt_of_lt hi)
  set A := (t + 1) / D
  set B := (t + 1) % D
  by_cases hiB : i < B
  · simp only [hiB, ↓reduceIte]
    constructor
    · intro h
      have := Nat.mul_le_mul_left D h
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · intro h
      by_contra h'
      have := Nat.mul_le_mul_left D (Nat.le_of_lt_succ (not_le.mp h'))
      omega
  · simp only [hiB, ↓reduceIte, Nat.add_zero]
    constructor
    · intro h
      have := Nat.mul_le_mul_left D h
      omega
    · intro h
      by_contra h'
      have := Nat.mul_le_mul_left D (Nat.succ_le_of_lt (not_le.mp h'))
      rw [Nat.mul_succ] at this
      omega

theorem runCount_le_two_pow {D R a t i : ℕ} (hR : R ≤ D * 2 ^ a) (ht : t < R) :
    runCount D t i ≤ 2 ^ a := by
  by_cases hi : i < D
  · exact (runCount_le_iff hi).mpr (by omega)
  · simp [runCount, hi]

/-- Slots of a run with label `> t` are those at positions `≥ runCount`. -/
theorem slotRow_gt_iff {D R a l t : ℕ} (ht : t < R) (x : Fin (2 ^ (a + l))) :
    t < (slotRow D R a l x).val ↔ runCount D t (x.val / 2 ^ a) ≤ x.val % 2 ^ a := by
  by_cases h : x.val / 2 ^ a < D ∧ x.val / 2 ^ a + D * (x.val % 2 ^ a) < R
  · rw [slotRow_val x h, runCount_le_iff h.1]
  · rw [slotRow_val' x h]
    simp only [show t < R + x.val by omega, true_iff]
    by_cases hi : x.val / 2 ^ a < D
    · exact (runCount_le_iff hi).mpr (by omega)
    · simp [runCount, hi]

/-- Rows `≤ t` of runs `[i₀, i₁)`. -/
def zeros (D t i₀ i₁ : ℕ) : ℕ := ∑ i ∈ Finset.Ico i₀ i₁, runCount D t i

theorem zeros_add {D t i₀ i₁ i₂ : ℕ} (h₁ : i₀ ≤ i₁) (h₂ : i₁ ≤ i₂) :
    zeros D t i₀ i₁ + zeros D t i₁ i₂ = zeros D t i₀ i₂ :=
  Finset.sum_Ico_consecutive _ h₁ h₂

theorem zeros_le {D R a t i₀ i₁ : ℕ} (hR : R ≤ D * 2 ^ a) (ht : t < R) :
    zeros D t i₀ i₁ ≤ (i₁ - i₀) * 2 ^ a := by
  unfold zeros
  have := Finset.sum_le_card_nsmul (Finset.Ico i₀ i₁) (runCount D t) (2 ^ a)
    fun i _ ↦ runCount_le_two_pow hR ht
  simpa using this

/-- `zeros` in closed form. -/
theorem zeros_eq (D t i₀ i₁ : ℕ) (h : i₀ ≤ i₁) :
    zeros D t i₀ i₁ = (t + 1) / D * (min i₁ D - i₀) + (min (min i₁ D) ((t + 1) % D) - i₀) := by
  induction i₁, h using Nat.le_induction with
  | base => simp [zeros]
  | succ i₁ h ih =>
    unfold zeros at ih ⊢
    rw [Finset.sum_Ico_succ_top h, ih]
    unfold runCount
    by_cases hi : i₁ < D
    · have e1 : min (i₁ + 1) D = i₁ + 1 := by omega
      have e2 : min i₁ D = i₁ := by omega
      have e3 : i₁ + 1 - i₀ = (i₁ - i₀) + 1 := by omega
      rw [e1, e2, e3, Nat.mul_succ]
      simp only [hi, ↓reduceIte]
      split_ifs <;> omega
    · have e1 : min (i₁ + 1) D = D := by omega
      have e2 : min i₁ D = D := by omega
      rw [e1, e2]
      simp [hi]

end Uniform

end
