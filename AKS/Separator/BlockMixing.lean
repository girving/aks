module
/-
  # Mixing Below a Threshold `γ`

  The block halver's excess bound (`RegularGraph.excess_shift_le`, threshold `1 / 2`) for any
  threshold `γ ≤ 1 / 2`: at most an `ε` fraction of the zeros ends above `γ` once
  `(1 - γ) β ^ (2T) + 4 ε (T δ + σ) ≤ 4 ε² γ`. The halver condition is the case `γ = 1 / 2`.
  This is the mixing step of a separator built directly as one block network.

  Key results:
  - `excess_param_le_gen`: the parameter arithmetic, with the best `s = γ - τ - p + 2εp`
  - `RegularGraph.excess_shift_le_gen`: densities following the walk have little excess over `γ`
  - `block_excess_le_gen`: the zeros of a block network above `γ · D · J` in their blocks
-/

public import AKS.Halver.BlockMixing

@[expose] public section

open Finset BigOperators

/-- The parameter arithmetic for threshold `γ`: `s = γ - τ - p + 2εp` in `sum_excess_le`. -/
theorem excess_param_le_gen {B ε τ p γ : ℝ} (hB0 : 0 ≤ B) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hτ0 : 0 ≤ τ) (hγ0 : 0 < γ) (hγ2 : γ ≤ 1 / 2)
    (cond : (1 - γ) * B + 4 * ε * τ ≤ 4 * ε ^ 2 * γ) (hp0 : 0 ≤ p) (hpγ : p ≤ γ) :
    0 < γ - τ - p + 2 * ε * p ∧
      (B * (p * (1 - p)) + (p + (τ - γ) + (γ - τ - p + 2 * ε * p)) ^ 2) /
        (4 * (γ - τ - p + 2 * ε * p)) ≤ ε * p := by
  have h1γ : 0 < 1 - γ := by linarith
  have hτε : τ ≤ ε * γ := by
    nlinarith [mul_nonneg h1γ.le hB0]
  have hs0 : 0 < γ - τ - p + 2 * ε * p := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * ε by linarith) (show 0 ≤ γ - p by linarith),
      mul_pos hε hγ0]
  refine ⟨hs0, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  -- Linear in `p` after dividing by `p`, so check `p = 0` and `p = γ`
  have key : B * (1 - p) + 4 * ε ^ 2 * p ≤ 4 * ε * (γ - τ - p + 2 * ε * p) := by
    have a1 : B * (1 - γ) + 4 * ε ^ 2 * γ ≤ 4 * ε * (γ - τ - γ + 2 * ε * γ) := by linarith
    have a0 : B ≤ 4 * ε * (γ - τ) := by
      -- from `a1`, since `ε ≤ 1 - γ + τ`
      have hB : B * (1 - γ) ≤ 4 * ε * (ε * γ - τ) := by linarith
      have h3 : 4 * ε * (ε * γ - τ) ≤ (1 - γ) * (4 * ε * (γ - τ)) := by
        nlinarith [mul_pos hε hγ0, mul_nonneg hε.le hτ0,
          mul_nonneg (mul_nonneg hε.le hγ0.le) (show 0 ≤ 1 - γ + τ - ε by linarith)]
      nlinarith
    -- interpolate: the inequality is affine in `p`
    have hw : 0 ≤ γ - p := by linarith
    have e : (B * (1 - p) + 4 * ε ^ 2 * p - 4 * ε * (γ - τ - p + 2 * ε * p)) * γ =
        (B - 4 * ε * (γ - τ)) * (γ - p) +
          (B * (1 - γ) + 4 * ε ^ 2 * γ - 4 * ε * (γ - τ - γ + 2 * ε * γ)) * p := by ring
    have : (B * (1 - p) + 4 * ε ^ 2 * p - 4 * ε * (γ - τ - p + 2 * ε * p)) * γ ≤ 0 := by
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.mpr a0) hw, mul_nonneg (sub_nonneg.mpr a1) hp0]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left key hp0]

/-- Densities that follow the walk up to a rounding error `δ` per round have little excess
    over `γ - σ`. -/
theorem RegularGraph.excess_shift_le_gen {N D : ℕ} (G : RegularGraph N D) (hD : 0 < D)
    {β ε δ σ p γ : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hσ : 0 ≤ σ) (hγ0 : 0 < γ) (hγ2 : γ ≤ 1 / 2) (T : ℕ)
    (hT : (1 - γ) * β ^ (2 * T) + 4 * ε * (T * δ + σ) ≤ 4 * ε ^ 2 * γ)
    (x : ℕ → Fin N → ℝ) (h0 : ∀ w, 0 ≤ x 0 w) (h1 : ∀ w, x 0 w ≤ 1) (mean : ∑ w, x 0 w = N * p)
    (hp0 : 0 ≤ p) (hpγ : p ≤ γ) (step : ∀ t w, x (t + 1) w ≤ G.avg (x t) w + δ) :
    ∑ w, max (x T w + σ - γ) 0 ≤ N * (ε * p) := by
  have all := iterate_le G.avg G.avg_mono (G.avg_add_const hD) x δ step T
  have var : ∑ w, (x 0 w - p) ^ 2 ≤ N * (p * (1 - p)) := by
    have : ∀ w, (x 0 w - p) ^ 2 ≤ (1 - 2 * p) * x 0 w + p ^ 2 := fun w ↦ by
      linarith [mul_nonneg (h0 w) (sub_nonneg.mpr (h1 w))]
    calc _ ≤ ∑ w, ((1 - 2 * p) * x 0 w + p ^ 2) := sum_le_sum fun w _ ↦ this w
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hB0 : 0 ≤ β ^ (2 * T) := by rw [pow_mul]; positivity
  obtain ⟨hs0, fin⟩ :=
    excess_param_le_gen hB0 hε hε2 (by positivity : 0 ≤ T * δ + σ) hγ0 hγ2 hT hp0 hpγ
  have ex := sum_excess_le (univ : Finset (Fin N)) (G.avg^[T] (x 0)) (μ := p)
    (V := β ^ (2 * T) * (p * (1 - p))) (T * δ + σ - γ) hs0
    (by rw [G.sum_avg_iterate hD, mean, card_univ, Fintype.card_fin])
    (by
      rw [card_univ, Fintype.card_fin]
      calc _ ≤ _ := G.walk_variance_le hD hβ (x 0) p mean T
        _ ≤ β ^ (2 * T) * (N * (p * (1 - p))) := mul_le_mul_of_nonneg_left var hB0
        _ = _ := by ring)
  rw [card_univ, Fintype.card_fin] at ex
  calc ∑ w, max (x T w + σ - γ) 0
      ≤ ∑ w, max (G.avg^[T] (x 0) w + (T * δ + σ - γ)) 0 :=
        sum_le_sum fun w _ ↦ max_le_max_right 0 (by linarith [all w])
    _ ≤ _ := ex
    _ ≤ _ := mul_le_mul_of_nonneg_left fin (Nat.cast_nonneg N)

/-- After `T` rounds, at most an `ε` fraction of the zeros lies beyond row `(γ - σ) · D · J` of
    its block, when there are at most `γ · D · J · N` zeros. -/
theorem block_excess_le_gen {N D J : ℕ} (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    {β ε γ σ : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hγ0 : 0 < γ)
    (hγ2 : γ ≤ 1 / 2) (hσ : 0 ≤ σ) (T : ℕ)
    (hT : (1 - γ) * β ^ (2 * T) + 2 * ε * T * (D - 1) / (D * J) + 4 * ε * σ ≤ 4 * ε ^ 2 * γ)
    (e : Equiv.Perm (Fin D)) (z : ℕ → Fin N → ℕ) (hz0 : ∀ w, z 0 w ≤ D * J)
    (hz : ∀ t w, z (t + 1) w =
      #{r : Fin (D * J) | r.val < z t (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))})
    (hK : ∑ w, (z 0 w : ℝ) ≤ γ * (D * J * N)) :
    ∑ w, max ((z T w : ℝ) - (γ - σ) * (D * J)) 0 ≤ ε * ∑ w, (z 0 w : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : (0 : ℝ) < D * J := by positivity
  have hS0 : 0 ≤ ∑ w, (z 0 w : ℝ) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have ex := G.excess_shift_le_gen hD hβ hε hε2 (δ := (D - 1) / (2 * (D * J))) (σ := σ)
    (p := (∑ w, (z 0 w : ℝ)) / (D * J * N)) (by
      have : (1 : ℝ) ≤ D := by exact_mod_cast hD
      apply div_nonneg <;> [linarith; positivity]) hσ hγ0 hγ2 T
    (by refine le_of_eq_of_le ?_ hT; field_simp; ring)
    (fun t w ↦ z t w / (D * J)) (fun w ↦ by positivity)
    (fun w ↦ by rw [div_le_one hR]; exact_mod_cast hz0 w)
    (by rw [← sum_div]; field_simp) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith)
    (fun t w ↦ block_step_le G hD hJ e (z t) w (z (t + 1) w) (hz t w))
  have e1 : ∀ w, max ((z T w : ℝ) - (γ - σ) * (D * J)) 0 =
      (D * J) * max ((z T w : ℝ) / (D * J) + σ - γ) 0 := by
    intro w
    rw [mul_max_of_nonneg _ _ hR.le, mul_zero]
    congr 1
    field_simp
    ring
  rw [sum_congr rfl fun w _ ↦ e1 w, ← mul_sum]
  calc (D * J : ℝ) * ∑ w, max ((z T w : ℝ) / (D * J) + σ - γ) 0
      ≤ (D * J) * (N * (ε * ((∑ w, (z 0 w : ℝ)) / (D * J * N)))) :=
        mul_le_mul_of_nonneg_left ex hR.le
    _ = ε * ∑ w, (z 0 w : ℝ) := by field_simp

end
