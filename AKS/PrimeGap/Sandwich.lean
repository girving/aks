module
/-
# Monotonicity sandwich (no integrals of step functions)

For `b ≥ 0`: `(ψ₁(x+h) - ψ₁(x))/h = ∑ b n · ((x+h-n)₊ - (x-n)₊)/h`, and each weight lies in
`[0, 1]`, equal to `1` for `n ≤ x` and `0` for `n > x + h`. So
`psiR b x ≤ (psi1R b (x+h) - psi1R b x)/h ≤ psiR b (x+h)`. Elementary.

Adapted from Banthia (2026), https://github.com/anotb/grh-bridge-lean; see `NOTICE`.
-/

public import AKS.PrimeGap.Defs

@[expose] public noncomputable section


namespace PrimeGap

/-- The increment of `ψ₁` splits into the full weight `h` on `n ≤ x` and partial weights on
`x < n ≤ x + h`. -/
theorem psi1R_add_sub_eq (b : ℕ → ℝ) {x h : ℝ} (hh : 0 ≤ h) :
    psi1R b (x + h) - psi1R b x = h * psiR b x +
      ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊, b n * (x + h - n) := by
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith))
  unfold psi1R psiR
  rw [← Finset.sum_sdiff hsub, Finset.mul_sum]
  have : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n * (x + h - n) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n * (x - n) + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h * b n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ ↦ by ring)
  rw [this]
  ring

/-- Bounds on the partial weights: `0 ≤ x + h - n ≤ h` for `x < n ≤ x + h`. -/
theorem mem_sdiff_bounds {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊) :
    0 ≤ x + h - n ∧ x + h - n ≤ h := by
  rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
  have hle : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).1 hn2
  have hlt : x < n := by
    have : ⌊x⌋₊ < n := by
      by_contra hcon
      exact hn3 ⟨hn1, not_lt.1 hcon⟩
    exact (Nat.floor_lt hx).1 this
  constructor <;> linarith

theorem psiR_le_psi1R_diff {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    psiR b x ≤ (psi1R b (x + h) - psi1R b x) / h := by
  rw [le_div_iff₀ hh, psi1R_add_sub_eq b hh.le]
  have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊, b n * (x + h - n) :=
    Finset.sum_nonneg (fun n hn ↦ mul_nonneg (hb n) (mem_sdiff_bounds hx hh.le hn).1)
  linarith

theorem psi1R_diff_le_psiR {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    (psi1R b (x + h) - psi1R b x) / h ≤ psiR b (x + h) := by
  rw [div_le_iff₀ hh, psi1R_add_sub_eq b hh.le]
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith))
  have hsplit : psiR b (x + h) = psiR b x +
      ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊, b n := by
    unfold psiR
    rw [← Finset.sum_sdiff hsub]
    ring
  have hle : ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊, b n * (x + h - n) ≤
      ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊, b n * h :=
    Finset.sum_le_sum (fun n hn ↦ mul_le_mul_of_nonneg_left
      (mem_sdiff_bounds hx hh.le hn).2 (hb n))
  rw [hsplit, add_mul, Finset.sum_mul]
  linarith

theorem psi1_ofReal (b : ℕ → ℝ) (y : ℝ) : psi1 (fun n ↦ (b n : ℂ)) y = (psi1R b y : ℂ) := by
  simp [psi1, psi1R]

end PrimeGap

end
