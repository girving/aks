module
/-
  # Averaged Prime Counts in a Residue Class under GRH

  Adapted from Banthia (2026), https://github.com/anotb/grh-bridge-lean; see `NOTICE`.

  - `psi1R_residueClass_diff_bound`: the average of `ψ(y; q, a)` over `x ≤ y ≤ x + h` is close to
    `(x - 1 + h / 2) / φ(q)`, with an explicit error
-/

public import AKS.PrimeGap.Engine
public import AKS.PrimeGap.Nonvanishing
public import AKS.PrimeGap.Orthogonality

@[expose] public noncomputable section


open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace PrimeGap

/-- The engine for one character mod `q`, constant uniform in `q` and `χ`. -/
theorem psi1_char_diff_bound (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) ⦃x h δ : ℝ⦄,
      1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
      ‖(psi1 (fun n ↦ χ n * (Λ n : ℂ)) (x + h) - psi1 (fun n ↦ χ n * (Λ n : ℂ)) x) / h
          - (if χ = 1 then 1 else 0) * ((x - 1 + h / 2 : ℝ) : ℂ)‖ ≤
        2880 / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (4 * q * ((x + h) / h + 5)) *
          Real.log ((x + h) / h + 5) := by
  exact fun q _ χ x h δ hx hh hδ hδ2 ↦
    engine (bridgeInput_entireL χ (fun s hs ↦ entireL_ne_zero_of_GRH hGRH χ hs)) hx hh hδ hδ2

/-- Averaged sums in a reduced residue class. -/
theorem psi1R_residueClass_diff_bound (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ ⦃x h δ : ℝ⦄, 1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
        |(psi1R (ArithmeticFunction.vonMangoldt.residueClass a) (x + h)
            - psi1R (ArithmeticFunction.vonMangoldt.residueClass a) x) / h
            - (x - 1 + h / 2) / q.totient| ≤
          2880 / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (4 * q * ((x + h) / h + 5)) *
            Real.log ((x + h) / h + 5) := by
  have hB := psi1_char_diff_bound hGRH
  intro q _ a ha x h δ hx hh hδ hδ2
  set z : DirichletCharacter ℂ q → ℂ := fun χ ↦
    (psi1 (fun n ↦ χ n * (Λ n : ℂ)) (x + h) - psi1 (fun n ↦ χ n * (Λ n : ℂ)) x) / h -
      (if χ = 1 then 1 else 0) * ((x - 1 + h / 2 : ℝ) : ℂ) with hz_def
  have hz := norm_average_le a z (fun χ ↦ hB q χ hx hh hδ hδ2)
  have hsum : ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ =
      ((∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psi1 (fun n ↦ χ n * (Λ n : ℂ)) (x + h)) -
        (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psi1 (fun n ↦ χ n * (Λ n : ℂ)) x)) / h -
      (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (if χ = 1 then (1 : ℂ) else 0)) *
        ((x - 1 + h / 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun χ _ ↦ ?_)
    simp only [hz_def]
    ring
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hkey : (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ =
      (((psi1R (ArithmeticFunction.vonMangoldt.residueClass a) (x + h)
          - psi1R (ArithmeticFunction.vonMangoldt.residueClass a) x) / h
          - (x - 1 + h / 2) / q.totient : ℝ) : ℂ) := by
    rw [hsum, sum_char_inv_mul_ite_one ha]
    push_cast
    rw [psi1R_residueClass_eq ha, psi1R_residueClass_eq ha]
    field_simp
  rw [hkey, Complex.norm_real, Real.norm_eq_abs] at hz
  exact hz

end PrimeGap

end
