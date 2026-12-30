module
/-
  # Gaps Between Primes `1 mod 4`

  LPS expanders exist on `q + 1` vertices for primes `q ≡ 1 (mod 4)`. Relative gaps between
  these primes tend to `0`, so large halvers lose nothing from the restriction.

  Key result:
  - `eventually_exists_prime_one_mod_four`: for `δ > 0` and all large `x`, there is such a
    prime in `(x, (1 + δ) x]`

  The bound is not effective: it follows from Mathlib's prime number theorem in arithmetic
  progressions (`Mathlib.NumberTheory.LSeries.WeakPNT`), which gives no explicit threshold.
  That is not enough for the depth constant of the full network: every stage also uses
  halvers on small bags, so the constant needs a bound that holds at every size.
-/

public import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section

open Filter Topology Finset

/-- Primes `1 mod 4` have relative gaps tending to `0`. -/
theorem eventually_exists_prime_one_mod_four {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ x < q ∧ (q : ℝ) ≤ (1 + δ) * x := by
  set F : ℝ → ℝ := fun x ↦ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ 1 [MOD 4], Real.log p
  have hF : Tendsto (fun x ↦ F x / x) atTop (𝓝 ((Nat.totient 4 : ℝ))⁻¹) :=
    Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 4) (a := 1) (by decide)
  have hc : (0 : ℝ) < ((Nat.totient 4 : ℝ))⁻¹ := by
    rw [show Nat.totient 4 = 2 by decide]; norm_num
  have hm : Tendsto (fun x : ℝ ↦ (1 + δ) * x) atTop atTop := tendsto_id.const_mul_atTop (by linarith)
  have hd := ((hF.comp hm).const_mul (1 + δ)).sub hF
  have hpos : 0 < (1 + δ) * ((Nat.totient 4 : ℝ))⁻¹ - ((Nat.totient 4 : ℝ))⁻¹ := by nlinarith
  filter_upwards [hd.eventually (lt_mem_nhds hpos), eventually_gt_atTop 0] with x hx hx0
  by_contra hne
  push Not at hne
  have hle : F ((1 + δ) * x) ≤ F x := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter, mem_Ioc] at hp ⊢
      refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
      by_contra hlt
      have h1 : x < p := (Nat.floor_lt hx0.le).mp (not_le.mp hlt)
      have h2 : (p : ℝ) ≤ (1 + δ) * x := (Nat.le_floor_iff (by positivity)).mp hp.1.2
      exact absurd h2 (not_le.mpr (hne p hp.2.1 hp.2.2 h1))
    · exact fun p _ _ ↦ Real.log_natCast_nonneg p
  have h3 : (1 + δ) * (F ((1 + δ) * x) / ((1 + δ) * x)) = F ((1 + δ) * x) / x := by
    have : (1 + δ) ≠ 0 := by positivity
    field_simp
  simp only [Function.comp_apply] at hx
  rw [h3, ← sub_div] at hx
  have := (div_pos_iff_of_pos_right hx0).mp hx
  linarith

end
