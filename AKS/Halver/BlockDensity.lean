module
/-
  # Density Bounds for the Block Halver

  Counting and averaging facts behind the block halver, which replaces the one-pass
  bipartite halver: each expander vertex sorts a block of `D * J` wires, and row
  `r = i + D * j` of a sorted block is sent along edge label `i`.

  Key results:
  - `row_count_le`: label `i` carries at most its fair share of a sorted block's zeros,
    up to rounding
  - `block_count_le`: a new block's zeros are at most the average over its neighbors,
    plus `(D - 1) / 2`
  - `iterate_le`: the rounding errors add up over rounds
  - `sum_excess_le`: a second-moment bound on the zeros above a threshold

  The construction is our own; we have not found it in the literature.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset BigOperators

/-! **One Round: Counting** -/

/-- Among the first `z` rows of a block, at most `(z + (D - 1 - i)) / D` have label `i`. -/
theorem row_count_le {D i : ℕ} (J z : ℕ) (hi : i < D) :
    D * #{j ∈ range J | i + D * j < z} ≤ z + (D - 1 - i) := by
  have hD : 0 < D := by omega
  have hsub : {j ∈ range J | i + D * j < z} ⊆ range ((z + (D - 1 - i)) / D) := by
    intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hD, Nat.add_mul, Nat.mul_comm j D]
    omega
  calc D * #{j ∈ range J | i + D * j < z}
      ≤ D * ((z + (D - 1 - i)) / D) :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_range _).le)
    _ ≤ z + (D - 1 - i) := Nat.mul_div_le _ _

/-- A block that takes its label-`i` rows from a sorted block with `z i` zeros has at most
    the average of the `z i`, plus `(D - 1) / 2`, zeros. -/
theorem block_count_le (D J : ℕ) (z : ℕ → ℕ) :
    2 * (D * ∑ i ∈ range D, #{j ∈ range J | i + D * j < z i}) ≤
      2 * ∑ i ∈ range D, z i + D * (D - 1) := by
  have h : D * ∑ i ∈ range D, #{j ∈ range J | i + D * j < z i} ≤
      ∑ i ∈ range D, z i + ∑ i ∈ range D, (D - 1 - i) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi ↦ row_count_le J (z i) (mem_range.mp hi)
  rw [sum_range_reflect (fun i ↦ i) D] at h
  have hg := sum_range_id_mul_two D
  omega

/-! **Many Rounds** -/

/-- If each round is at most a monotone, constant-shifting operator plus `δ`, then `T` rounds
    are at most `T` applications of the operator plus `T * δ`. -/
theorem iterate_le {ι : Type*} (A : (ι → ℝ) → ι → ℝ) (hmono : Monotone A)
    (hshift : ∀ f c, A (fun i ↦ f i + c) = fun i ↦ A f i + c)
    (p : ℕ → ι → ℝ) (δ : ℝ) (hp : ∀ t i, p (t + 1) i ≤ A (p t) i + δ) (T : ℕ) (i : ι) :
    p T i ≤ A^[T] (p 0) i + T * δ := by
  induction T generalizing i with
  | zero => simp
  | succ T ih =>
    have h : A (p T) i ≤ A (fun i ↦ A^[T] (p 0) i + T * δ) i := hmono (fun i ↦ ih i) i
    rw [hshift] at h
    rw [Function.iterate_succ_apply']
    push_cast
    linarith [hp T i]

/-! **Zeros Above a Threshold** -/

/-- Pointwise second-moment bound: `max x 0 ≤ (x + s)² / (4s)` for `s > 0`. -/
theorem max_zero_le_sq {s : ℝ} (hs : 0 < s) (x : ℝ) : max x 0 ≤ (x + s) ^ 2 / (4 * s) := by
  rw [le_div_iff₀ (by positivity)]
  rcases max_cases x 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (x - s), sq_nonneg (x + s)]

/-- If `y` has mean `μ` and total squared deviation at most `n * V`, the total excess of
    `y + c` over zero is at most `n * (V + (μ + c + s)²) / (4s)`, for any `s > 0`. -/
theorem sum_excess_le {ι : Type*} (S : Finset ι) (y : ι → ℝ) {μ V s : ℝ} (c : ℝ) (hs : 0 < s)
    (hmean : ∑ i ∈ S, y i = #S * μ) (hvar : ∑ i ∈ S, (y i - μ) ^ 2 ≤ #S * V) :
    ∑ i ∈ S, max (y i + c) 0 ≤ #S * ((V + (μ + c + s) ^ 2) / (4 * s)) := by
  have hsq : ∑ i ∈ S, (y i + c + s) ^ 2 = ∑ i ∈ S, (y i - μ) ^ 2 + #S * (μ + c + s) ^ 2 := by
    have h : ∀ i ∈ S, (y i + c + s) ^ 2 =
        (y i - μ) ^ 2 + (2 * (μ + c + s) * y i + (μ + c + s) * (c + s - μ)) := fun i _ ↦ by ring
    rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, ← mul_sum, hmean, sum_const, nsmul_eq_mul]
    ring
  calc ∑ i ∈ S, max (y i + c) 0
      ≤ ∑ i ∈ S, (y i + c + s) ^ 2 / (4 * s) := sum_le_sum fun i _ ↦ max_zero_le_sq hs _
    _ = (∑ i ∈ S, (y i - μ) ^ 2 + #S * (μ + c + s) ^ 2) / (4 * s) := by rw [← sum_div, hsq]
    _ ≤ (#S * V + #S * (μ + c + s) ^ 2) / (4 * s) := by gcongr
    _ = #S * ((V + (μ + c + s) ^ 2) / (4 * s)) := by ring

end
