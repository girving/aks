module
/-
# `entireL`: entire, nonvanishing on `re s ≥ 1`, and `-L'/L` as a Dirichlet series

Contains modified code from grh `src/Lib/Analytic/EntireLFunction.lean` (lsernau/grh-lean
@ 72fead1, Copyright 2026 Anthropic, PBC, Apache-2.0; the readable edition has the same
Lean v4.35.0 / Mathlib 56a00585 pin). Changes: namespace `New` → `ErdosGRH`, `entireL` restated
in `ErdosGRH.Bridge.Defs`, `analyticAt_entireL` replaced by `differentiable_entireL`,
names qualified.

Adapted from Banthia (2026), https://github.com/anotb/grh-bridge-lean; see `NOTICE`.
-/

public import AKS.PrimeGap.Defs

@[expose] public noncomputable section


open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace PrimeGap

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- Source: grh `EntireLFunction.lean:124` (`New.analyticAt_entireL`). -/
theorem differentiable_entireL : Differentiable ℂ (entireL χ) := by
  rw [entireL]
  split_ifs with hχ
  exacts [DirichletCharacter.differentiable_LFunctionTrivChar₁ N,
    DirichletCharacter.differentiable_LFunction hχ]

/-- Source: grh `EntireLFunction.lean:131` (`New.entireL_ne_zero`). -/
theorem entireL_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]
  split_ifs with hχ
  · obtain rfl | hs_ne := eq_or_ne s 1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne]
      exact mul_ne_zero (sub_ne_zero.2 hs_ne)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne) hs)
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- `∑ χ(n) Λ(n) n^{-s} = 1_{χ = 1}/(s - 1) - (entireL χ)'/(entireL χ)` for `re s > 1`.
Source: grh `EntireLFunction.lean:143` (`New.LSeriesHasSum_mul_vonMangoldt`). -/
theorem LSeriesHasSum_mul_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * (Λ n : ℂ)) s
      ((if χ = 1 then 1 else 0) / (s - 1) - logDeriv (entireL χ) s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  have hs_ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  have h_series : LSeries (fun n : ℕ ↦ χ n * (Λ n : ℂ)) s =
      -deriv χ.LFunction s / χ.LFunction s := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  have hL_ne : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inr hs_ne) hs.le
  rw [h_series, entireL, logDeriv_apply]
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [ite_eq_left rfl, ite_eq_left rfl,
      DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one N hs_ne,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne,
      DirichletCharacter.LFunctionTrivChar]
    field_simp [sub_ne_zero.2 hs_ne]
    ring
  · simp [hχ, neg_div]

end PrimeGap

end
