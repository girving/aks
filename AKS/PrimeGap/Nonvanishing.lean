module
/-
# Where GRH enters, and the `BridgeInput` instance for Dirichlet characters

The only use of GRH in the whole bridge is `entireL χ s ≠ 0` for `re s > 1/2`.
`bridgeInput_entireL` takes that nonvanishing as a hypothesis, so the `q = 1` pipeline can use the
weaker `ZetaNonvanishingRightOfHalf` (implied by Mathlib's `RiemannHypothesis` and by GRH alike).

Adapted from Banthia (2026), https://github.com/anotb/grh-bridge-lean; see `NOTICE`.
-/

public import AKS.PrimeGap.LowerBound

@[expose] public noncomputable section


open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace PrimeGap

/-- `ζ(s) ≠ 0` for `re s > 1/2`, `s ≠ 1`: the only input the `q = 1` pipeline needs. -/
def ZetaNonvanishingRightOfHalf : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0

/-- Trivial zeros have negative real part. Same argument as
`PrimeGap.Smoke.riemannZeta_ne_zero_of_half_lt_re` (`Smoke.lean`). -/
theorem zetaNonvanishing_of_RH (hRH : RiemannHypothesis) : ZetaNonvanishingRightOfHalf := by
  intro s hs h1 h
  have hnt : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at hs
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have := hRH s h hnt h1
  linarith

/-- `hGRH 1 1 s hs (.inr hs1)` and `DirichletCharacter.LFunction_modOne_eq`. -/
theorem zetaNonvanishing_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ZetaNonvanishingRightOfHalf := by
  intro s hs hs1
  have := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (.inr hs1)
  rwa [DirichletCharacter.LFunction_modOne_eq] at this

/-- GRH, in the form the engine uses. -/
theorem entireL_ne_zero_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) : entireL χ s ≠ 0 := by
  rw [entireL]
  split_ifs with hχ
  · obtain rfl | hs1 := eq_or_ne s 1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.2 hs1) (hGRH N 1 s hs (.inr hs1))
  · exact hGRH N χ s hs (.inl hχ)

/-- `q = 1`: `entireL 1 = (s - 1) ζ(s)` away from `1`. -/
theorem entireL_one_ne_zero_of_zeta (hζ : ZetaNonvanishingRightOfHalf) {s : ℂ}
    (hs : 1 / 2 < s.re) : entireL (1 : DirichletCharacter ℂ 1) s ≠ 0 := by
  rw [entireL, ite_eq_left rfl]
  obtain rfl | hs1 := eq_or_ne s 1
  · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    exact mul_ne_zero (sub_ne_zero.2 hs1) (hζ s hs hs1)

/-- The `BridgeInput` instance, uniform in `N`: `M = 4N`, `ρ = 1_{χ = 1}`. -/
theorem bridgeInput_entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hne : ∀ s : ℂ, 1 / 2 < s.re → entireL χ s ≠ 0) :
    BridgeInput (fun n : ℕ ↦ χ n * (Λ n : ℂ)) (entireL χ) (if χ = 1 then 1 else 0) (4 * N) where
  coeff_le n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
  differentiable := differentiable_entireL χ
  hasSum _ hs := LSeriesHasSum_mul_vonMangoldt χ hs
  ne_zero := hne
  one_le_M := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    linarith
  growth _ hs := norm_entireL_le χ hs
  lower t := quarter_le_norm_entireL_two χ t

end PrimeGap

end
