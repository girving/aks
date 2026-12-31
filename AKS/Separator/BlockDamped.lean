module
/-
  # Damped Rounding in the Padded Block Network

  `RegularGraph.excess_damped_le` for the padded block network. Each round's density of real zeros
  in a block is within `(D + 1) / (2 D J)` of the walk's average, in both directions, and the
  network keeps the number of zeros and of padding zeros. The threshold row is shifted by the
  padding rows `A + 1` themselves, not charged again as `(A + 1) / (D J)` of the density: the
  separator's threshold row already counts the padding.

  Key results:
  - `row_count_ge`, `block_count_ge`: lower bounds matching `row_count_le`, `block_count_le`
  - `block_step_pad_abs_le`: one round, both directions
  - `block_excess_pad_damped`: few real zeros beyond row `c · D J + A + 1`
-/

public import AKS.Halver.BlockPad
public import AKS.Separator.Damped

@[expose] public section

open Finset BigOperators

/-- Label `i` carries at least its fair share of a sorted block's zeros, less `i`. -/
theorem row_count_ge {D i : ℕ} (J z : ℕ) (hi : i < D) (hz : z ≤ D * J) :
    z ≤ D * #{j ∈ range J | i + D * j < z} + i := by
  have hD : 0 < D := by omega
  by_cases hzi : z ≤ i
  · omega
  set m := (z - i + (D - 1)) / D with hm
  have hsub : range m ⊆ {j ∈ range J | i + D * j < z} := by
    intro j hj
    simp only [mem_range, mem_filter] at hj ⊢
    have h1 : (j + 1) * D ≤ z - i + (D - 1) := (Nat.le_div_iff_mul_le hD).mp hj
    rw [Nat.add_mul, one_mul, Nat.mul_comm] at h1
    have h2 : i + D * j < z := by omega
    refine ⟨?_, h2⟩
    by_contra h
    have : D * J ≤ D * j := Nat.mul_le_mul_left _ (not_lt.mp h)
    omega
  have hmD : z - i ≤ D * m := by
    have e := Nat.div_add_mod (z - i + (D - 1)) D
    have r := Nat.mod_lt (z - i + (D - 1)) hD
    rw [← hm] at e
    omega
  have hc : m ≤ #{j ∈ range J | i + D * j < z} := (card_range m).symm.le.trans (card_le_card hsub)
  have := Nat.mul_le_mul_left D hc
  omega

/-- The labels together carry at least the zeros of their blocks, less `D (D - 1) / 2`. -/
theorem block_count_ge (D J : ℕ) (z : ℕ → ℕ) (hz : ∀ i < D, z i ≤ D * J) :
    2 * ∑ i ∈ range D, z i ≤ 2 * (D * ∑ i ∈ range D, #{j ∈ range J | i + D * j < z i}) +
      D * (D - 1) := by
  have h : ∑ i ∈ range D, z i ≤
      D * ∑ i ∈ range D, #{j ∈ range J | i + D * j < z i} + ∑ i ∈ range D, i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi ↦ row_count_ge J (z i) (mem_range.mp hi) (hz i (mem_range.mp hi))
  have hg := sum_range_id_mul_two D
  omega

/-- One round, from below: the density of a block is at least the average over its neighbors,
    less rounding. -/
theorem block_step_ge {N D J : ℕ} (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (e : Equiv.Perm (Fin D)) (z : Fin N → ℕ) (hz : ∀ u, z u ≤ D * J) (w : Fin N) (y : ℕ)
    (hy : y = #{r : Fin (D * J) | r.val < z (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))}) :
    G.avg (fun w ↦ z w / (D * J)) w - (D - 1) / (2 * (D * J)) ≤ (y : ℝ) / (D * J) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have c : 2 * ∑ i, z (G.neighbor w i) ≤ 2 * (D * y) + D * (D - 1) := by
    rw [hy, card_label_lt hD fun i ↦ z (G.neighbor w (e i)),
      ← Equiv.sum_comp e fun i ↦ z (G.neighbor w i)]
    have b := block_count_ge D J (fun i ↦ if h : i < D then z (G.neighbor w (e ⟨i, h⟩)) else 0)
      fun i hi ↦ by simp only [hi, dite_true]; exact hz _
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ #{j ∈ range J | i + D * j <
      if h : i < D then z (G.neighbor w (e ⟨i, h⟩)) else 0}),
      ← Fin.sum_univ_eq_sum_range (fun i ↦
      if h : i < D then z (G.neighbor w (e ⟨i, h⟩)) else 0)] at b
    simpa only [Fin.is_lt, dite_true, Fin.eta] using b
  have c' : 2 * ∑ i, (z (G.neighbor w i) : ℝ) ≤ 2 * ((D : ℝ) * y) + D * (D - 1) := by
    have := Nat.cast_le (α := ℝ).mpr c
    push_cast [Nat.cast_sub (show 1 ≤ D from hD)] at this
    exact this
  have a : G.avg (fun w ↦ (z w : ℝ) / (D * J)) w - (D - 1) / (2 * (D * J)) =
      (2 * ∑ i, (z (G.neighbor w i) : ℝ) - D * (D - 1)) / (2 * D) / (D * J) := by
    simp only [RegularGraph.avg]
    rw [← sum_div]
    field_simp
  rw [a]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- One round of the padded network, in both directions: the density of real zeros is within
    `(D + 1) / (2 D J)` of the average over the neighbors. -/
theorem block_step_pad_abs_le {N D J : ℕ} (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (e : Equiv.Perm (Fin D)) (z a : Fin N → ℕ) (hz : ∀ u, z u ≤ D * J) (w : Fin N) (A : ℕ)
    (hA : A + 1 ≤ D * J) (haA : ∀ u, A ≤ a u ∧ a u ≤ A + 1) (y b : ℕ)
    (hy : y = #{r : Fin (D * J) | r.val < z (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))})
    (hb : b = #{r : Fin (D * J) | r.val < a (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))}) :
    |((y : ℝ) - b) / (D * J) - G.avg (fun w ↦ ((z w : ℝ) - a w) / (D * J)) w| ≤
      (D + 1) / (2 * (D * J)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have up := block_step_pad_le G hD hJ e z a w A (by omega) haA y b hy hb
  have zs := block_step_ge G hD hJ e z hz w y hy
  have bA : b ≤ A + 1 := by
    rw [hb]
    exact (card_lt_mono fun r ↦ (haA _).2).trans (card_val_lt (A + 1) hA).le
  have bA' : (b : ℝ) ≤ A + 1 := by exact_mod_cast bA
  have avg_a : (A : ℝ) / (D * J) ≤ G.avg (fun w ↦ (a w : ℝ) / (D * J)) w := by
    unfold RegularGraph.avg
    rw [le_div_iff₀ hD']
    calc (A : ℝ) / (D * J) * D = ∑ _i : Fin D, (A : ℝ) / (D * J) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun i _ ↦ by
            show (A : ℝ) / (D * J) ≤ (a (G.neighbor w i) : ℝ) / (D * J)
            gcongr
            exact_mod_cast (haA _).1
  have lin : G.avg (fun w ↦ ((z w : ℝ) - a w) / (D * J)) w =
      G.avg (fun w ↦ (z w : ℝ) / (D * J)) w - G.avg (fun w ↦ (a w : ℝ) / (D * J)) w := by
    unfold RegularGraph.avg
    rw [← sub_div, ← sum_sub_distrib]
    simp only [sub_div]
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  rw [lin]
  have : (y : ℝ) / (D * J) - (A + 1) / (D * J) ≤ ((y : ℝ) - b) / (D * J) := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e1 : -((D + 1 : ℝ) / (2 * (D * J))) = -((D - 1) / (2 * (D * J))) - (A + 1) / (D * J) +
      A / (D * J) := by
    field_simp
    ring
  linarith

/-- After `T` rounds few real zeros lie beyond row `c · D J + A + 1` of their block, when `a t w`
    of the zeros in block `w` are padding, with `A ≤ a t w ≤ A + 1`, and there are at most
    `γ · D J N` real zeros. -/
theorem block_excess_pad_damped {N D J : ℕ} (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    {β ε δ c γ p₀ κ Q : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hδ : (D + 1) / (2 * (D * J)) ≤ δ) (T A : ℕ) (hA : A + 1 ≤ D * J)
    (H : DampedCond β ε δ c γ p₀ κ Q T)
    (e : Equiv.Perm (Fin D)) (z a : ℕ → Fin N → ℕ) (hz0 : ∀ t w, z t w ≤ D * J)
    (haz : ∀ w, a 0 w ≤ z 0 w) (ha0 : ∀ w, A ≤ a 0 w ∧ a 0 w ≤ A + 1)
    (hz : ∀ t w, z (t + 1) w =
      #{r : Fin (D * J) | r.val < z t (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))})
    (ha : ∀ t w, a (t + 1) w =
      #{r : Fin (D * J) | r.val < a t (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))})
    (hzs : ∀ t, ∑ w, z t w = ∑ w, z 0 w) (has : ∀ t, ∑ w, a t w = ∑ w, a 0 w)
    (hK : ∑ w, ((z 0 w : ℝ) - a 0 w) ≤ γ * (D * J * N)) :
    ∑ w, max ((z T w : ℝ) - (c * (D * J) + (A + 1))) 0 ≤ ε * ∑ w, ((z 0 w : ℝ) - a 0 w) := by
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
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have mean : ∀ t, ∑ w, ((z t w : ℝ) - a t w) / (D * J) = N * (S / (D * J * N)) := fun t ↦ by
    rw [← sum_div, sum_sub_distrib]
    have e1 : ∑ w, (z t w : ℝ) = ∑ w, (z 0 w : ℝ) := by exact_mod_cast hzs t
    have e2 : ∑ w, (a t w : ℝ) = ∑ w, (a 0 w : ℝ) := by exact_mod_cast has t
    rw [e1, e2, hS, sum_sub_distrib]
    field_simp
  have ex := G.excess_damped_le hD hβ hε hδ0 H (p := S / (D * J * N))
    (fun t w ↦ ((z t w : ℝ) - a t w) / (D * J))
    (fun w ↦ div_nonneg (sub_nonneg.mpr (by exact_mod_cast hle 0 w)) hR.le)
    (fun w ↦ by
      rw [div_le_one hR]
      have : (z 0 w : ℝ) ≤ D * J := by exact_mod_cast hz0 0 w
      have : (0 : ℝ) ≤ a 0 w := Nat.cast_nonneg _
      linarith)
    mean (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    (fun t w ↦ (block_step_pad_abs_le G hD hJ e (z t) (a t) (hz0 t) w A hA (haA t)
      (z (t + 1) w) (a (t + 1) w) (hz t w) (ha t w)).trans hδ)
  calc ∑ w, max ((z T w : ℝ) - (c * (D * J) + (A + 1))) 0
      ≤ ∑ w, D * J * max (((z T w : ℝ) - a T w) / (D * J) - c) 0 := by
        refine sum_le_sum fun w _ ↦ ?_
        rw [mul_max_of_nonneg _ _ hR.le, mul_zero]
        refine max_le_max_right 0 ?_
        have : (a T w : ℝ) ≤ A + 1 := by exact_mod_cast (haA T w).2
        have e : (D : ℝ) * J * (((z T w : ℝ) - a T w) / (D * J) - c) =
            z T w - a T w - c * (D * J) := by
          field_simp
        rw [e]
        linarith
    _ = D * J * ∑ w, max (((z T w : ℝ) - a T w) / (D * J) - c) 0 := by rw [mul_sum]
    _ ≤ D * J * (N * (ε * (S / (D * J * N)))) := mul_le_mul_of_nonneg_left ex hR.le
    _ = _ := by field_simp

end
