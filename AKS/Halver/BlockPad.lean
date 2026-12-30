module
/-
  # Padding the Block Halver

  To fit the block halver to any even number of wires, pad the grid with `⊥` wires at the start
  and `⊤` wires at the end. In each block the `⊥` wires fill the top `a` rows, where `a` is `A`
  or `A + 1`, so they are an almost uniform background that the walk leaves alone. Counting
  only the real zeros, the error stays proportional to their number; the padding only lowers the
  threshold by at most `(A + 1) / (D * J)` and adds `1` to the rounding of each round.

  Key results:
  - `block_step_pad_le`: one round, for the real zeros
  - `block_excess_pad_le`: `block_excess_le` for the real zeros
-/

public import AKS.Halver.BlockMixing

@[expose] public section

open Finset BigOperators

theorem card_val_lt {R : ℕ} (a : ℕ) (ha : a ≤ R) : #{r : Fin R | r.val < a} = a := by
  rw [← card_map Fin.valEmbedding]
  refine (congrArg card ?_).trans (card_range a)
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩

theorem card_lt_mono {R : ℕ} {f g : Fin R → ℕ} (h : ∀ r, f r ≤ g r) :
    #{r : Fin R | r.val < f r} ≤ #{r : Fin R | r.val < g r} :=
  card_le_card fun r hr ↦ by
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact hr.trans_le (h r)

/-- One round for the real zeros: the zeros `z` less the padding `a`, which is `A` or `A + 1`
    in every block. -/
theorem block_step_pad_le {N D J : ℕ} (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (e : Equiv.Perm (Fin D)) (z a : Fin N → ℕ) (w : Fin N) (A : ℕ) (hA : A ≤ D * J)
    (haA : ∀ u, A ≤ a u ∧ a u ≤ A + 1) (y b : ℕ)
    (hy : y = #{r : Fin (D * J) | r.val < z (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))})
    (hb : b = #{r : Fin (D * J) | r.val < a (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))}) :
    ((y : ℝ) - b) / (D * J) ≤
      G.avg (fun w ↦ ((z w : ℝ) - a w) / (D * J)) w + (D + 1) / (2 * (D * J)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have zs := block_step_le G hD hJ e z w y hy
  have bA : A ≤ b := by
    rw [hb]
    exact (card_val_lt A hA).symm.le.trans (card_lt_mono fun r ↦ (haA _).1)
  have bA' : (A : ℝ) ≤ b := by exact_mod_cast bA
  have avg_a : G.avg (fun w ↦ (a w : ℝ) / (D * J)) w ≤ (A + 1) / (D * J) := by
    unfold RegularGraph.avg
    rw [div_le_iff₀ hD']
    calc ∑ i, (a (G.neighbor w i) : ℝ) / (D * J) ≤ ∑ _i : Fin D, ((A : ℝ) + 1) / (D * J) :=
          sum_le_sum fun i _ ↦ by
            gcongr
            exact_mod_cast (haA _).2
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have lin : G.avg (fun w ↦ ((z w : ℝ) - a w) / (D * J)) w =
      G.avg (fun w ↦ (z w : ℝ) / (D * J)) w - G.avg (fun w ↦ (a w : ℝ) / (D * J)) w := by
    unfold RegularGraph.avg
    rw [← sub_div, ← sum_sub_distrib]
    simp only [sub_div]
  rw [lin]
  have : ((y : ℝ) - b) / (D * J) ≤ (y : ℝ) / (D * J) - A / (D * J) := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e1 : (D - 1 : ℝ) / (2 * (D * J)) - A / (D * J) =
      -((A + 1) / (D * J)) + (D + 1) / (2 * (D * J)) := by
    field_simp
    ring
  linarith

/-- After `T` rounds, at most an `ε` fraction of the real zeros is in the bottom half. Here
    `z t w` counts all zeros of block `w` after round `t`, and `a t w ≤ z t w` the padding
    among them, which follows the same rule and is `A` or `A + 1` at the start. -/
theorem block_excess_pad_le {N D J : ℕ} (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    {β ε : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (T A : ℕ)
    (hA : A + 1 ≤ D * J)
    (hT : β ^ (2 * T) + 4 * ε * T * (D + 1) / (D * J) + 8 * ε * (A + 1) / (D * J) ≤ 4 * ε ^ 2)
    (e : Equiv.Perm (Fin D)) (z a : ℕ → Fin N → ℕ) (hz0 : ∀ w, z 0 w ≤ D * J)
    (haz : ∀ w, a 0 w ≤ z 0 w) (ha0 : ∀ w, A ≤ a 0 w ∧ a 0 w ≤ A + 1)
    (hz : ∀ t w, z (t + 1) w =
      #{r : Fin (D * J) | r.val < z t (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))})
    (ha : ∀ t w, a (t + 1) w =
      #{r : Fin (D * J) | r.val < a t (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))})
    (hK : 2 * ∑ w, (z 0 w - a 0 w) ≤ D * J * N) :
    ∑ w, max ((z T w : ℝ) - D * J / 2) 0 ≤ ε * ∑ w, ((z 0 w : ℝ) - a 0 w) := by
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
  have cast0 : ∀ w, ((z 0 w - a 0 w : ℕ) : ℝ) = z 0 w - a 0 w := fun w ↦
    Nat.cast_sub (hle 0 w)
  set S := ∑ w, ((z 0 w : ℝ) - a 0 w) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun w _ ↦ sub_nonneg.mpr (by exact_mod_cast hle 0 w)
  have hK' : 2 * S ≤ D * J * N := by
    have := Nat.cast_le (α := ℝ).mpr hK
    push_cast [Nat.cast_sum, cast0] at this
    rw [hS]
    linarith
  have hσ : (0 : ℝ) ≤ (A + 1) / (D * J) := by positivity
  have ex := G.excess_shift_le hD hβ hε hε2 (δ := (D + 1) / (2 * (D * J)))
    (σ := (A + 1) / (D * J)) (p := S / (D * J * N)) (by positivity) hσ T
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
    (by
      rw [div_le_iff₀ (by positivity)]
      linarith)
    (fun t w ↦ block_step_pad_le G hD hJ e (z t) (a t) w A (by omega) (haA t) (z (t + 1) w)
      (a (t + 1) w) (hz t w) (ha t w))
  calc ∑ w, max ((z T w : ℝ) - D * J / 2) 0
      ≤ ∑ w, D * J * max (((z T w : ℝ) - a T w) / (D * J) + (A + 1) / (D * J) - 1 / 2) 0 := by
        refine sum_le_sum fun w _ ↦ ?_
        rw [mul_max_of_nonneg _ _ hR.le, mul_zero]
        refine max_le_max_right 0 ?_
        have : (a T w : ℝ) ≤ A + 1 := by exact_mod_cast (haA T w).2
        have e : (D : ℝ) * J * (((z T w : ℝ) - a T w) / (D * J) + (A + 1) / (D * J) - 1 / 2) =
            z T w - a T w + (A + 1) - D * J / 2 := by
          field_simp
        rw [e]
        linarith
    _ = D * J * ∑ w, max (((z T w : ℝ) - a T w) / (D * J) + (A + 1) / (D * J) - 1 / 2) 0 := by
        rw [mul_sum]
    _ ≤ D * J * (N * (ε * (S / (D * J * N)))) := mul_le_mul_of_nonneg_left ex hR.le
    _ = _ := by field_simp

end
