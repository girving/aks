module
/-
  # Damped Rounding in the Padded Block Network

  `RegularGraph.excess_damped_le` for the padded block network on blocks of `R` rows, where round
  `t` labels row `r` by `r % D t` and need not divide `R`. Each round's density of real zeros in a
  block is within `(D t + 1) / (2 R)` of the walk's average, in both directions, and the network
  keeps the number of zeros and of padding zeros. The threshold row is shifted by the padding
  rows `A + 1` themselves, not charged again as `(A + 1) / R` of the density: the separator's
  threshold row already counts the padding.

  Key results:
  - `row_count_ge`, `block_count_ge`: lower bounds matching `row_count_le`, `block_count_le`
  - `card_label_lt_rows`: the rows below each label's zero count, by label
  - `block_step_pad_abs_le`: one round, both directions
  - `block_excess_pad_damped`: few real zeros beyond row `c · R + A + 1`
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

/-- The rows of `R` below the zero count of their label `r % D`, by label, when every count is at
    most `R`. -/
theorem card_label_lt_rows {R D : ℕ} (hD : 0 < D) (z : Fin D → ℕ) (hz : ∀ i, z i ≤ R) :
    #{r : Fin R | r.val < z ⟨r.val % D, Nat.mod_lt _ hD⟩} =
      ∑ i : Fin D, #{j ∈ range R | i.val + D * j < z i} := by
  rw [card_eq_sum_card_fiberwise (t := univ)
    (f := fun r : Fin R ↦ (⟨r.val % D, Nat.mod_lt _ hD⟩ : Fin D)) fun _ _ ↦ by simp]
  refine sum_congr rfl fun i _ ↦ ?_
  refine card_nbij (fun r ↦ r.val / D) ?_ ?_ ?_
  · intro r hr
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_range] at hr ⊢
    obtain ⟨h, rfl⟩ := hr
    refine ⟨(Nat.div_le_self _ _).trans_lt r.isLt, by simpa only [Nat.mod_add_div] using h⟩
  · intro r hr s hs h
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr hs h
    have m : r.val % D = s.val % D := congrArg Fin.val (hr.2.trans hs.2.symm)
    apply Fin.ext
    rw [← Nat.mod_add_div r.val D, ← Nat.mod_add_div s.val D, m, h]
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    have lt : i.val + D * j < R := hj.2.trans_le (hz i)
    have m : (i.val + D * j) % D = i.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have q : (i.val + D * j) / D = j := by
      rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    refine ⟨⟨i.val + D * j, lt⟩, ?_, q⟩
    have e : (⟨(i.val + D * j) % D, Nat.mod_lt _ hD⟩ : Fin D) = i := Fin.ext m
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, e, and_true]
    exact hj.2

/-- One round: twice the label counts, times `D`, are within `D (D - 1)` of twice the
    neighbors' zeros, from either side. -/
theorem block_step_count {N D R : ℕ} (G : RegularGraph N D) (hD : 0 < D)
    (e : Equiv.Perm (Fin D)) (z : Fin N → ℕ) (hz : ∀ u, z u ≤ R) (w : Fin N) (y : ℕ)
    (hy : y = #{r : Fin R | r.val < z (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))}) :
    2 * (D * y) ≤ 2 * ∑ i, z (G.neighbor w i) + D * (D - 1) ∧
      2 * ∑ i, z (G.neighbor w i) ≤ 2 * (D * y) + D * (D - 1) := by
  set f : ℕ → ℕ := fun i ↦ if h : i < D then z (G.neighbor w (e ⟨i, h⟩)) else 0
  have hf : ∀ i < D, f i ≤ D * R := fun i hi ↦ by
    simp only [f, hi, dite_true]
    exact (hz _).trans (Nat.le_mul_of_pos_left R hD)
  have ey : y = ∑ i ∈ range D, #{j ∈ range R | i + D * j < f i} := by
    rw [hy, card_label_lt_rows hD (fun i ↦ z (G.neighbor w (e i))) fun i ↦ hz _]
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ #{j ∈ range R | i + D * j < f i})]
    simp only [f, Fin.is_lt, dite_true, Fin.eta]
  have ez : ∑ i, z (G.neighbor w i) = ∑ i ∈ range D, f i := by
    rw [← Fin.sum_univ_eq_sum_range f, ← Equiv.sum_comp e fun i ↦ z (G.neighbor w i)]
    simp only [f, Fin.is_lt, dite_true, Fin.eta]
  rw [ey, ez]
  exact ⟨block_count_le D R f, block_count_ge D R f hf⟩

/-- One round of the padded network, in both directions: the density of real zeros is within
    `(D + 1) / (2 R)` of the average over the neighbors. -/
theorem block_step_pad_abs_le {N D R : ℕ} (G : RegularGraph N D) (hD : 0 < D) (hR : 0 < R)
    (e : Equiv.Perm (Fin D)) (z a : Fin N → ℕ) (hz : ∀ u, z u ≤ R) (w : Fin N) (A : ℕ)
    (hA : A + 1 ≤ R) (haA : ∀ u, A ≤ a u ∧ a u ≤ A + 1) (y b : ℕ)
    (hy : y = #{r : Fin R | r.val < z (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))})
    (hb : b = #{r : Fin R | r.val < a (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))}) :
    |((y : ℝ) - b) / R - G.avg (fun w ↦ ((z w : ℝ) - a w) / R) w| ≤ (D + 1) / (2 * R) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨c1, c2⟩ := block_step_count G hD e z hz w y hy
  have c1' : 2 * ((D : ℝ) * y) ≤ 2 * ∑ i, (z (G.neighbor w i) : ℝ) + D * (D - 1) := by
    have := Nat.cast_le (α := ℝ).mpr c1
    push_cast [Nat.cast_sub (show 1 ≤ D from hD)] at this
    exact this
  have c2' : 2 * ∑ i, (z (G.neighbor w i) : ℝ) ≤ 2 * ((D : ℝ) * y) + D * (D - 1) := by
    have := Nat.cast_le (α := ℝ).mpr c2
    push_cast [Nat.cast_sub (show 1 ≤ D from hD)] at this
    exact this
  have bA : A ≤ b ∧ b ≤ A + 1 := by
    rw [hb]
    exact ⟨(card_val_lt A (by omega)).symm.le.trans (card_lt_mono fun r ↦ (haA _).1),
      (card_lt_mono fun r ↦ (haA _).2).trans (card_val_lt (A + 1) hA).le⟩
  have b1 : (A : ℝ) ≤ b := by exact_mod_cast bA.1
  have b2 : (b : ℝ) ≤ A + 1 := by exact_mod_cast bA.2
  have sa1 : (D : ℝ) * A ≤ ∑ i, (a (G.neighbor w i) : ℝ) := by
    calc (D : ℝ) * A = ∑ _i : Fin D, (A : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i _ ↦ by exact_mod_cast (haA _).1
  have sa2 : ∑ i, (a (G.neighbor w i) : ℝ) ≤ D * (A + 1) := by
    calc ∑ i, (a (G.neighbor w i) : ℝ) ≤ ∑ _i : Fin D, ((A : ℝ) + 1) :=
          sum_le_sum fun i _ ↦ by exact_mod_cast (haA _).2
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have avg : G.avg (fun w ↦ ((z w : ℝ) - a w) / R) w =
      (∑ i, (z (G.neighbor w i) : ℝ) - ∑ i, (a (G.neighbor w i) : ℝ)) / D / R := by
    unfold RegularGraph.avg
    rw [← sum_div, ← sum_sub_distrib]
    field_simp
  rw [avg, abs_le]
  have key : ∀ X : ℝ, X / R - (∑ i, (z (G.neighbor w i) : ℝ) -
      ∑ i, (a (G.neighbor w i) : ℝ)) / D / R =
      (D * X - (∑ i, (z (G.neighbor w i) : ℝ) - ∑ i, (a (G.neighbor w i) : ℝ))) / (D * R) :=
    fun X ↦ by field_simp
  rw [key, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have e : (D + 1 : ℝ) / (2 * R) * (D * R) = D * (D + 1) / 2 := by field_simp
  have e' : -((D + 1 : ℝ) / (2 * R)) * (D * R) = -(D * (D + 1) / 2) := by
    rw [neg_mul, e]
  rw [e, e']
  constructor <;> nlinarith

/-- After `T ≥ 1` rounds few real zeros lie beyond row `c · R + A + 1` of their block, when
    round `t` labels row `r` by `r % D t` and takes it from the neighbor of that label in `G t`,
    `a t w` of the zeros in block `w` are padding, with `A ≤ a t w ≤ A + 1`, and there are at
    most `γ · R N` real zeros. -/
theorem block_excess_pad_damped {N R : ℕ} {D : ℕ → ℕ} (G : (t : ℕ) → RegularGraph N (D t))
    (hD : ∀ t, 0 < D t) (hR : 0 < R) {β : ℕ → ℝ} {ε c γ p₀ κ B Q Δ δL : ℝ}
    (hβ : ∀ t, spectralGap (G t) ≤ β t) (hε : 0 < ε) (T A : ℕ) (hT : 1 ≤ T) (hA : A + 1 ≤ R)
    (hB : (∏ t ∈ range T, β t) ^ 2 ≤ B)
    (hΔ : ∑ t ∈ range T, ((D t : ℝ) + 1) / (2 * R) ≤ Δ)
    (hδL : ((D (T - 1) : ℝ) + 1) / (2 * R) ≤ δL)
    (hQ : ∑ k ∈ range (T - 1), ((D k : ℝ) + 1) / (2 * R) * ∏ s ∈ Ico (k + 1) T, β s ≤ Q)
    (H : DampedCond ε c γ p₀ κ B Q Δ δL) (e : (t : ℕ) → Equiv.Perm (Fin (D t)))
    (z a : ℕ → Fin N → ℕ) (hz0 : ∀ t w, z t w ≤ R)
    (haz : ∀ w, a 0 w ≤ z 0 w) (ha0 : ∀ w, A ≤ a 0 w ∧ a 0 w ≤ A + 1)
    (hz : ∀ t w, z (t + 1) w =
      #{r : Fin R | r.val < z t ((G t).neighbor w (e t ⟨r.val % D t, Nat.mod_lt _ (hD t)⟩))})
    (ha : ∀ t w, a (t + 1) w =
      #{r : Fin R | r.val < a t ((G t).neighbor w (e t ⟨r.val % D t, Nat.mod_lt _ (hD t)⟩))})
    (hzs : ∀ t, ∑ w, z t w = ∑ w, z 0 w) (has : ∀ t, ∑ w, a t w = ∑ w, a 0 w)
    (hK : ∑ w, ((z 0 w : ℝ) - a 0 w) ≤ γ * (R * N)) :
    ∑ w, max ((z T w : ℝ) - (c * R + (A + 1))) 0 ≤ ε * ∑ w, ((z 0 w : ℝ) - a 0 w) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have haA : ∀ t w, A ≤ a t w ∧ a t w ≤ A + 1 := by
    intro t
    induction t with
    | zero => exact ha0
    | succ t ih =>
      intro w
      rw [ha]
      constructor
      · exact (card_val_lt (R := R) A (by omega)).symm.le.trans
          (card_lt_mono fun r ↦ (ih _).1)
      · exact (card_lt_mono fun r ↦ (ih _).2).trans (card_val_lt (R := R) (A + 1) hA).le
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
  have mean : ∀ t, ∑ w, ((z t w : ℝ) - a t w) / R = N * (S / (R * N)) := fun t ↦ by
    rw [← sum_div, sum_sub_distrib]
    have e1 : ∑ w, (z t w : ℝ) = ∑ w, (z 0 w : ℝ) := by exact_mod_cast hzs t
    have e2 : ∑ w, (a t w : ℝ) = ∑ w, (a 0 w : ℝ) := by exact_mod_cast has t
    rw [e1, e2, hS, sum_sub_distrib]
    field_simp
  have ex := RegularGraph.excess_damped_le G hD (δ := fun t ↦ ((D t : ℝ) + 1) / (2 * R))
    (p := S / (R * N)) hT hβ hε (fun t ↦ by positivity) hB hΔ hδL hQ H
    (fun t w ↦ ((z t w : ℝ) - a t w) / R)
    (fun w ↦ div_nonneg (sub_nonneg.mpr (by exact_mod_cast hle 0 w)) hR'.le)
    (fun w ↦ by
      rw [div_le_one hR']
      have : (z 0 w : ℝ) ≤ R := by exact_mod_cast hz0 0 w
      have : (0 : ℝ) ≤ a 0 w := Nat.cast_nonneg _
      linarith)
    mean (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    (fun t w ↦ block_step_pad_abs_le (G t) (hD t) hR (e t) (z t) (a t) (hz0 t) w A hA (haA t)
      (z (t + 1) w) (a (t + 1) w) (hz t w) (ha t w))
  calc ∑ w, max ((z T w : ℝ) - (c * R + (A + 1))) 0
      ≤ ∑ w, R * max (((z T w : ℝ) - a T w) / R - c) 0 := by
        refine sum_le_sum fun w _ ↦ ?_
        rw [mul_max_of_nonneg _ _ hR'.le, mul_zero]
        refine max_le_max_right 0 ?_
        have : (a T w : ℝ) ≤ A + 1 := by exact_mod_cast (haA T w).2
        have e : (R : ℝ) * (((z T w : ℝ) - a T w) / R - c) = z T w - a T w - c * R := by
          field_simp
        rw [e]
        linarith
    _ = R * ∑ w, max (((z T w : ℝ) - a T w) / R - c) 0 := by rw [mul_sum]
    _ ≤ R * (N * (ε * (S / (R * N)))) := mul_le_mul_of_nonneg_left ex hR'.le
    _ = _ := by field_simp

end
