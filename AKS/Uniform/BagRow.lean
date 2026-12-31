module
/-
  # A Row of Numbers as One Number

  Programs have no arrays, so a row `f 0, …, f (m - 1)` of numbers below `B` is held as the
  single number `rowEnc f B m = ∑ i < m, f i · B^i`. `rowEnc_digit` reads entry `j` back as
  `rowEnc f B m / B^j % B` (`0` past the end).
-/

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Uniform

/-- `f 0, …, f (m - 1)` as the digits of one number in base `B`. -/
def rowEnc (f : ℕ → ℕ) (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => rowEnc f B m + f m * B ^ m

theorem rowEnc_lt {f : ℕ → ℕ} {B : ℕ} : ∀ m, (∀ i < m, f i < B) → rowEnc f B m < B ^ m
  | 0, _ => by simp [rowEnc]
  | m + 1, h => by
    have ih := rowEnc_lt m fun i hi ↦ h i (by omega)
    have hm := h m (by omega)
    have : (f m + 1) * B ^ m ≤ B * B ^ m := Nat.mul_le_mul_right _ hm
    rw [rowEnc, pow_succ]; nlinarith

/-- Entry `j` of a row: `rowEnc f B m / B^j % B` is `f j` for `j < m`, else `0`. -/
theorem rowEnc_digit {f : ℕ → ℕ} {B : ℕ} (hB : 0 < B) : ∀ m, (∀ i < m, f i < B) → ∀ j,
    rowEnc f B m / B ^ j % B = if j < m then f j else 0
  | 0, _, j => by simp [rowEnc]
  | m + 1, h, j => by
    have ih := rowEnc_digit hB m (fun i hi ↦ h i (by omega)) j
    have hlt := rowEnc_lt m (fun i hi ↦ h i (by omega))
    have hBj : 0 < B ^ j := Nat.pow_pos hB
    rcases lt_trichotomy j m with hj | rfl | hj
    · obtain ⟨d, rfl⟩ : ∃ d, m = j + 1 + d := ⟨m - j - 1, by omega⟩
      have e : rowEnc f B (j + 1 + d + 1) =
          rowEnc f B (j + 1 + d) + B ^ j * (B * (f (j + 1 + d) * B ^ d)) := by
        rw [rowEnc]; ring
      rw [e, Nat.add_mul_div_left _ _ hBj, Nat.add_mul_mod_self_left, ih]
      simp only [show j < j + 1 + d by omega, show j < j + 1 + d + 1 by omega, ↓reduceIte]
    · rw [rowEnc, Nat.mul_comm (f j), Nat.add_mul_div_left _ _ hBj, Nat.div_eq_of_lt hlt,
        Nat.zero_add, Nat.mod_eq_of_lt (h j (by omega))]
      simp only [show j < j + 1 by omega, ↓reduceIte]
    · have h1 := rowEnc_lt (m + 1) h
      have h2 : B ^ (m + 1) ≤ B ^ j := Nat.pow_le_pow_right hB hj
      rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]
      simp only [show ¬ j < m + 1 by omega, ↓reduceIte]

/-- A row whose only nonzero entry is the first. -/
theorem rowEnc_single {f : ℕ → ℕ} {B : ℕ} (h : ∀ i, 0 < i → f i = 0) :
    ∀ m, rowEnc f B (m + 1) = f 0
  | 0 => by simp [rowEnc]
  | m + 1 => by rw [rowEnc, rowEnc_single h m, h (m + 1) (by omega), Nat.zero_mul, Nat.add_zero]

end Uniform

end
