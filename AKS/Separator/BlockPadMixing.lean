module
/-
  # Padded Mixing Below a Threshold `γ`

  `block_excess_pad_le` (threshold `1 / 2`) for any threshold `γ ≤ 1 / 2`: `A` or `A + 1` rows of
  padding zeros in every block shift the threshold by `(A + 1) / (D J)`, like the rounding.

  Key results:
  - `block_excess_pad_le_gen`
-/

public import AKS.Halver.BlockPad
public import AKS.Separator.BlockMixing

@[expose] public section

open Finset BigOperators

/-- After `T` rounds, few real zeros lie beyond row `(γ - σ) · D · J`, when `a t w` of the zeros
    in block `w` are padding, with `A ≤ a t w ≤ A + 1`, and there are at most `γ · D J N` real
    zeros. -/
theorem block_excess_pad_le_gen {N D J : ℕ} (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    {β ε γ σ : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hγ0 : 0 < γ)
    (hγ2 : γ ≤ 1 / 2) (hσ : 0 ≤ σ) (T A : ℕ) (hA : A + 1 ≤ D * J)
    (hT : (1 - γ) * β ^ (2 * T) + 2 * ε * T * (D + 1) / (D * J) + 4 * ε * (A + 1) / (D * J) +
      4 * ε * σ ≤ 4 * ε ^ 2 * γ)
    (e : Equiv.Perm (Fin D)) (z a : ℕ → Fin N → ℕ) (hz0 : ∀ w, z 0 w ≤ D * J)
    (haz : ∀ w, a 0 w ≤ z 0 w) (ha0 : ∀ w, A ≤ a 0 w ∧ a 0 w ≤ A + 1)
    (hz : ∀ t w, z (t + 1) w =
      #{r : Fin (D * J) | r.val < z t (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))})
    (ha : ∀ t w, a (t + 1) w =
      #{r : Fin (D * J) | r.val < a t (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))})
    (hK : ∑ w, ((z 0 w : ℝ) - a 0 w) ≤ γ * (D * J * N)) :
    ∑ w, max ((z T w : ℝ) - (γ - σ) * (D * J)) 0 ≤ ε * ∑ w, ((z 0 w : ℝ) - a 0 w) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : (0 : ℝ) < D * J := by positivity
  have haA : ∀ t w, A ≤ a t w ∧ a t w ≤ A + 1 := by
    intro t
    induction t with
    | zero => exact ha0
    | succ t ih =>
      intro w
      rw [ha]
      constructor
      · exact (card_val_lt (R := D * J) A (by omega)).symm.le.trans
          (card_lt_mono fun r ↦ (ih _).1)
      · exact (card_lt_mono fun r ↦ (ih _).2).trans (card_val_lt (R := D * J) (A + 1) hA).le
  have hle : ∀ t w, a t w ≤ z t w := by
    intro t
    induction t with
    | zero => exact haz
    | succ t ih =>
      intro w
      rw [ha, hz]
      exact card_lt_mono fun r ↦ ih _
  set S := ∑ w, ((z 0 w : ℝ) - a 0 w) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun w _ ↦ sub_nonneg.mpr (by exact_mod_cast hle 0 w)
  have hσ' : (0 : ℝ) ≤ (A + 1) / (D * J) + σ := by positivity
  have ex := G.excess_shift_le_gen hD hβ hε hε2 (δ := (D + 1) / (2 * (D * J)))
    (σ := (A + 1) / (D * J) + σ) (p := S / (D * J * N)) (by positivity) hσ' hγ0 hγ2 T
    (by refine le_of_eq_of_le ?_ hT; field_simp; ring)
    (fun t w ↦ ((z t w : ℝ) - a t w) / (D * J))
    (fun w ↦ div_nonneg (sub_nonneg.mpr (by exact_mod_cast hle 0 w)) hR.le)
    (fun w ↦ by
      rw [div_le_one hR]
      have := hz0 w
      have : (z 0 w : ℝ) ≤ D * J := by exact_mod_cast this
      have : (0 : ℝ) ≤ a 0 w := Nat.cast_nonneg _
      linarith)
    (by rw [← sum_div, ← hS]; field_simp) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith)
    (fun t w ↦ block_step_pad_le G hD hJ e (z t) (a t) w A (by omega) (haA t) (z (t + 1) w)
      (a (t + 1) w) (hz t w) (ha t w))
  calc ∑ w, max ((z T w : ℝ) - (γ - σ) * (D * J)) 0
      ≤ ∑ w, D * J * max (((z T w : ℝ) - a T w) / (D * J) + ((A + 1) / (D * J) + σ) - γ) 0 := by
        refine sum_le_sum fun w _ ↦ ?_
        rw [mul_max_of_nonneg _ _ hR.le, mul_zero]
        refine max_le_max_right 0 ?_
        have : (a T w : ℝ) ≤ A + 1 := by exact_mod_cast (haA T w).2
        have e : (D : ℝ) * J * (((z T w : ℝ) - a T w) / (D * J) + ((A + 1) / (D * J) + σ) - γ) =
            z T w - a T w + (A + 1) + σ * (D * J) - γ * (D * J) := by
          field_simp
          ring
        rw [e]
        linarith
    _ = D * J * ∑ w, max (((z T w : ℝ) - a T w) / (D * J) + ((A + 1) / (D * J) + σ) - γ) 0 := by
        rw [mul_sum]
    _ ≤ D * J * (N * (ε * (S / (D * J * N)))) := mul_le_mul_of_nonneg_left ex hR.le
    _ = _ := by field_simp

end
