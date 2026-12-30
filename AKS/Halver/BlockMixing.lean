module
/-
  # Zeros in the Blocks Mix

  The numbers of zeros in the blocks of the block halver evolve by a graph walk, up to rounding.
  An expander therefore brings almost all blocks close to the average, which bounds the zeros in
  the bottom half.

  Key results:
  - `walk_variance_le`: `T` steps of the walk shrink the variance by `β ^ (2 * T)`
  - `block_excess_le`: at most an `ε` fraction of the zeros lie in the bottom half, if
    `β ^ (2 * T) + 4 * ε * T * (D - 1) / (D * J) ≤ 4 * ε ^ 2`
-/

public import AKS.Graph.Regular
public import AKS.Halver.BlockDensity
public import Mathlib.Data.Nat.Count

@[expose] public section

open Finset BigOperators

/-! **The Walk** -/

variable {n d : ℕ}

/-- Average of `f` over the neighbors. -/
noncomputable def RegularGraph.avg (G : RegularGraph n d) (f : Fin n → ℝ) (v : Fin n) : ℝ :=
  (∑ i, f (G.neighbor v i)) / d

theorem RegularGraph.avg_mono (G : RegularGraph n d) : Monotone G.avg := fun f g h v ↦ by
  unfold RegularGraph.avg
  gcongr with i
  exact h _

theorem RegularGraph.avg_add_const (G : RegularGraph n d) (hd : 0 < d) (f : Fin n → ℝ) (c : ℝ) :
    G.avg (fun i ↦ f i + c) = fun i ↦ G.avg f i + c := by
  have : (d : ℝ) ≠ 0 := by positivity
  funext v
  simp only [RegularGraph.avg, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem RegularGraph.sum_avg (G : RegularGraph n d) (hd : 0 < d) (f : Fin n → ℝ) :
    ∑ v, G.avg f v = ∑ v, f v := by
  have : (d : ℝ) ≠ 0 := by positivity
  simp only [RegularGraph.avg]
  rw [← sum_div, G.sum_neighbor_eq f]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum]
  field_simp

theorem RegularGraph.sum_avg_iterate (G : RegularGraph n d) (hd : 0 < d) (f : Fin n → ℝ) (T : ℕ) :
    ∑ v, G.avg^[T] f v = ∑ v, f v := by
  induction T with
  | zero => rfl
  | succ T ih => rw [Function.iterate_succ_apply', G.sum_avg hd, ih]

theorem RegularGraph.avg_iterate_add_const (G : RegularGraph n d) (hd : 0 < d) (f : Fin n → ℝ)
    (c : ℝ) (T : ℕ) : G.avg^[T] (fun i ↦ f i + c) = fun i ↦ G.avg^[T] f i + c := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih, G.avg_add_const hd, Function.iterate_succ_apply']

theorem RegularGraph.sum_avg_sq_le (G : RegularGraph n d) {β : ℝ} (hβ : spectralGap G ≤ β)
    (f : Fin n → ℝ) (hf : ∑ v, f v = 0) : ∑ v, G.avg f v ^ 2 ≤ β ^ 2 * ∑ v, f v ^ 2 := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 f
  have hx : ∀ v, (G.walkCLM - meanCLM n) x v = G.avg f v := fun v ↦ by
    change G.walkCLM x v - meanCLM n x v = _
    rw [G.walkCLM_apply, meanCLM_apply]
    change G.avg f v - (∑ v, f v) / n = _
    rw [hf, zero_div, sub_zero]
  have h : ‖(G.walkCLM - meanCLM n) x‖ ≤ β * ‖x‖ :=
    ((G.walkCLM - meanCLM n).le_opNorm x).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simp only [hx, Real.norm_eq_abs, sq_abs] at h2
  exact h2

theorem RegularGraph.walk_variance_le (G : RegularGraph n d) (hd : 0 < d) {β : ℝ}
    (hβ : spectralGap G ≤ β) (f : Fin n → ℝ) (μ : ℝ) (hf : ∑ v, f v = n * μ) (T : ℕ) :
    ∑ v, (G.avg^[T] f v - μ) ^ 2 ≤ β ^ (2 * T) * ∑ v, (f v - μ) ^ 2 := by
  have h0 : ∑ v, (f v - μ) = 0 := by
    rw [sum_sub_distrib, hf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
  have key : ∑ v, G.avg^[T] (fun v ↦ f v - μ) v ^ 2 ≤ β ^ (2 * T) * ∑ v, (f v - μ) ^ 2 := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Function.iterate_succ_apply']
      have h := G.sum_avg_sq_le hβ (G.avg^[T] fun v ↦ f v - μ) (by rw [G.sum_avg_iterate hd, h0])
      calc _ ≤ _ := h
        _ ≤ β ^ 2 * (β ^ (2 * T) * ∑ v, (f v - μ) ^ 2) := by gcongr
        _ = _ := by ring
  have e := G.avg_iterate_add_const hd f (-μ) T
  simp only [← sub_eq_add_neg] at e
  rwa [e] at key

/-! **Blocks** -/

/-- Counting over `Fin (D * J)` by label `r % D` and position `r / D`. -/
theorem card_label_lt {D J : ℕ} (hD : 0 < D) (z : Fin D → ℕ) :
    #{r : Fin (D * J) | r.val < z ⟨r.val % D, Nat.mod_lt _ hD⟩} =
      ∑ i : Fin D, #{j ∈ range J | i.val + D * j < z i} := by
  rw [card_eq_sum_card_fiberwise (t := univ)
    (f := fun r : Fin (D * J) ↦ (⟨r.val % D, Nat.mod_lt _ hD⟩ : Fin D)) fun _ _ ↦ by simp]
  refine sum_congr rfl fun i _ ↦ ?_
  refine card_nbij (fun r ↦ r.val / D) ?_ ?_ ?_
  · intro r hr
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_range] at hr ⊢
    obtain ⟨h, rfl⟩ := hr
    exact ⟨Nat.div_lt_of_lt_mul r.isLt, by simpa only [Nat.mod_add_div] using h⟩
  · intro r hr s hs h
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr hs h
    have m : r.val % D = s.val % D := congrArg Fin.val (hr.2.trans hs.2.symm)
    apply Fin.ext
    rw [← Nat.mod_add_div r.val D, ← Nat.mod_add_div s.val D, m, h]
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    have lt : i.val + D * j < D * J := by
      have := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hj.1)
      rw [Nat.mul_succ] at this
      have := i.isLt
      omega
    have m : (i.val + D * j) % D = i.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have q : (i.val + D * j) / D = j := by
      rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    refine ⟨⟨i.val + D * j, lt⟩, ?_, q⟩
    have e : (⟨(i.val + D * j) % D, Nat.mod_lt _ hD⟩ : Fin D) = i := Fin.ext m
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, e, and_true]
    exact hj.2

/-- The parameter arithmetic: `s` is the best threshold in `sum_excess_le`. -/
theorem excess_param_le {B ε τ p : ℝ} (hB0 : 0 ≤ B) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hτ0 : 0 ≤ τ)
    (cond : B + 8 * ε * τ ≤ 4 * ε ^ 2) (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) :
    0 < 1 / 2 - τ - p + 2 * ε * p ∧
      (B * (p * (1 - p)) + (p + (τ - 1 / 2) + (1 / 2 - τ - p + 2 * ε * p)) ^ 2) /
        (4 * (1 / 2 - τ - p + 2 * ε * p)) ≤ ε * p := by
  have hτε : 2 * τ ≤ ε := by
    by_contra h
    nlinarith [mul_pos hε (sub_pos.mpr (not_le.mp h))]
  have hs0 : 0 < 1 / 2 - τ - p + 2 * ε * p := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * ε by linarith) (show 0 ≤ 1 / 2 - p by linarith)]
  refine ⟨hs0, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  -- Linear in `p` after dividing by `p`, so check `p = 0` and `p = 1 / 2`
  have key : B * (1 - p) + 4 * ε ^ 2 * p ≤ 4 * ε * (1 / 2 - τ - p + 2 * ε * p) := by
    have a0 : B ≤ 4 * ε * (1 / 2 - τ) := by
      nlinarith [mul_nonneg hε.le (show 0 ≤ 1 / 2 - ε by linarith), mul_nonneg hε.le hτ0]
    have a1 : B + 4 * ε ^ 2 ≤ 4 * ε * (2 * ε - 2 * τ) := by linarith
    linarith [mul_nonneg (sub_nonneg.mpr a0) (show 0 ≤ 1 - 2 * p by linarith),
      mul_nonneg (sub_nonneg.mpr a1) hp0]
  linarith [mul_le_mul_of_nonneg_left key hp0]

/-- Densities that follow the walk up to a rounding error `δ` per round have little excess
    over `1 / 2 - σ`. -/
theorem RegularGraph.excess_shift_le {N D : ℕ} (G : RegularGraph N D) (hD : 0 < D)
    {β ε δ σ p : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hσ : 0 ≤ σ) (T : ℕ) (hT : β ^ (2 * T) + 8 * ε * (T * δ + σ) ≤ 4 * ε ^ 2)
    (x : ℕ → Fin N → ℝ) (h0 : ∀ w, 0 ≤ x 0 w) (h1 : ∀ w, x 0 w ≤ 1) (mean : ∑ w, x 0 w = N * p)
    (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (step : ∀ t w, x (t + 1) w ≤ G.avg (x t) w + δ) :
    ∑ w, max (x T w + σ - 1 / 2) 0 ≤ N * (ε * p) := by
  have all := iterate_le G.avg G.avg_mono (G.avg_add_const hD) x δ step T
  have var : ∑ w, (x 0 w - p) ^ 2 ≤ N * (p * (1 - p)) := by
    have : ∀ w, (x 0 w - p) ^ 2 ≤ (1 - 2 * p) * x 0 w + p ^ 2 := fun w ↦ by
      linarith [mul_nonneg (h0 w) (sub_nonneg.mpr (h1 w))]
    calc _ ≤ ∑ w, ((1 - 2 * p) * x 0 w + p ^ 2) := sum_le_sum fun w _ ↦ this w
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hB0 : 0 ≤ β ^ (2 * T) := by rw [pow_mul]; positivity
  obtain ⟨hs0, fin⟩ := excess_param_le hB0 hε hε2 (by positivity : 0 ≤ T * δ + σ) hT hp0 hp2
  have ex := sum_excess_le (univ : Finset (Fin N)) (G.avg^[T] (x 0)) (μ := p)
    (V := β ^ (2 * T) * (p * (1 - p))) (T * δ + σ - 1 / 2) hs0
    (by rw [G.sum_avg_iterate hD, mean, card_univ, Fintype.card_fin])
    (by
      rw [card_univ, Fintype.card_fin]
      calc _ ≤ _ := G.walk_variance_le hD hβ (x 0) p mean T
        _ ≤ β ^ (2 * T) * (N * (p * (1 - p))) := mul_le_mul_of_nonneg_left var hB0
        _ = _ := by ring)
  rw [card_univ, Fintype.card_fin] at ex
  calc ∑ w, max (x T w + σ - 1 / 2) 0
      ≤ ∑ w, max (G.avg^[T] (x 0) w + (T * δ + σ - 1 / 2)) 0 :=
        sum_le_sum fun w _ ↦ max_le_max_right 0 (by linarith [all w])
    _ ≤ _ := ex
    _ ≤ _ := mul_le_mul_of_nonneg_left fin (Nat.cast_nonneg N)

/-- `excess_shift_le` with `σ = 0`. -/
theorem RegularGraph.excess_le {N D : ℕ} (G : RegularGraph N D) (hD : 0 < D) {β ε δ p : ℝ}
    (hβ : spectralGap G ≤ β) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hδ : 0 ≤ δ) (T : ℕ)
    (hT : β ^ (2 * T) + 8 * ε * (T * δ) ≤ 4 * ε ^ 2) (x : ℕ → Fin N → ℝ)
    (h0 : ∀ w, 0 ≤ x 0 w) (h1 : ∀ w, x 0 w ≤ 1) (mean : ∑ w, x 0 w = N * p) (hp0 : 0 ≤ p)
    (hp2 : p ≤ 1 / 2) (step : ∀ t w, x (t + 1) w ≤ G.avg (x t) w + δ) :
    ∑ w, max (x T w - 1 / 2) 0 ≤ N * (ε * p) := by
  have h := G.excess_shift_le hD hβ hε hε2 hδ le_rfl T (by rwa [add_zero]) x h0 h1 mean hp0 hp2 step
  simpa only [add_zero] using h

/-- One round: the density of a block is at most the average over its neighbors, plus rounding. -/
theorem block_step_le {N D J : ℕ} (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (e : Equiv.Perm (Fin D)) (z : Fin N → ℕ) (w : Fin N) (y : ℕ)
    (hy : y = #{r : Fin (D * J) | r.val < z (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))}) :
    (y : ℝ) / (D * J) ≤ G.avg (fun w ↦ z w / (D * J)) w + (D - 1) / (2 * (D * J)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have c : 2 * (D * y) ≤ 2 * ∑ i, z (G.neighbor w i) + D * (D - 1) := by
    rw [hy, card_label_lt hD fun i ↦ z (G.neighbor w (e i)),
      ← Equiv.sum_comp e fun i ↦ z (G.neighbor w i)]
    have b := block_count_le D J fun i ↦ if h : i < D then z (G.neighbor w (e ⟨i, h⟩)) else 0
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ #{j ∈ range J | i + D * j <
      if h : i < D then z (G.neighbor w (e ⟨i, h⟩)) else 0}),
      ← Fin.sum_univ_eq_sum_range (fun i ↦
      if h : i < D then z (G.neighbor w (e ⟨i, h⟩)) else 0)] at b
    simpa only [Fin.is_lt, dite_true, Fin.eta] using b
  have c' : 2 * ((D : ℝ) * y) ≤ 2 * ∑ i, (z (G.neighbor w i) : ℝ) + D * (D - 1) := by
    have := Nat.cast_le (α := ℝ).mpr c
    push_cast [Nat.cast_sub (show 1 ≤ D from hD)] at this
    exact this
  have a : G.avg (fun w ↦ (z w : ℝ) / (D * J)) w + (D - 1) / (2 * (D * J)) =
      (2 * ∑ i, (z (G.neighbor w i) : ℝ) + D * (D - 1)) / (2 * D) / (D * J) := by
    simp only [RegularGraph.avg]
    rw [← sum_div]
    field_simp
  rw [a]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- After `T` rounds, at most an `ε` fraction of the zeros is in the bottom half. Here `z t w` is
    the number of zeros in block `w` after round `t`, and row `r` of a block comes from the
    neighbor along edge `e (r % D)`. -/
theorem block_excess_le {N D J : ℕ} (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J) {β ε : ℝ}
    (hβ : spectralGap G ≤ β) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (T : ℕ)
    (hT : β ^ (2 * T) + 4 * ε * T * (D - 1) / (D * J) ≤ 4 * ε ^ 2)
    (e : Equiv.Perm (Fin D)) (z : ℕ → Fin N → ℕ) (hz0 : ∀ w, z 0 w ≤ D * J)
    (hz : ∀ t w, z (t + 1) w =
      #{r : Fin (D * J) | r.val < z t (G.neighbor w (e ⟨r.val % D, Nat.mod_lt _ hD⟩))})
    (hK : 2 * ∑ w, z 0 w ≤ D * J * N) :
    ∑ w, max ((z T w : ℝ) - D * J / 2) 0 ≤ ε * ∑ w, (z 0 w : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : (0 : ℝ) < D * J := by positivity
  have hD1 : (0 : ℝ) ≤ D - 1 := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hS0 : 0 ≤ ∑ w, (z 0 w : ℝ) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have ex := G.excess_le hD hβ hε hε2 (δ := (D - 1) / (2 * (D * J)))
    (p := (∑ w, (z 0 w : ℝ)) / (D * J * N)) (by positivity) T
    (by refine le_of_eq_of_le ?_ hT; field_simp; ring)
    (fun t w ↦ z t w / (D * J)) (fun w ↦ by positivity)
    (fun w ↦ by rw [div_le_one hR]; exact_mod_cast hz0 w)
    (by rw [← sum_div]; field_simp) (by positivity)
    (by
      rw [div_le_iff₀ (by positivity)]
      have : (2 * ∑ w, (z 0 w : ℝ)) ≤ D * J * N := by exact_mod_cast hK
      linarith)
    (fun t w ↦ block_step_le G hD hJ e (z t) w (z (t + 1) w) (hz t w))
  calc ∑ w, max ((z T w : ℝ) - D * J / 2) 0
      = ∑ w, D * J * max ((z T w : ℝ) / (D * J) - 1 / 2) 0 := by
        refine sum_congr rfl fun w _ ↦ ?_
        rw [mul_max_of_nonneg _ _ hR.le, mul_zero]
        congr 1
        field_simp
    _ = D * J * ∑ w, max ((z T w : ℝ) / (D * J) - 1 / 2) 0 := by rw [mul_sum]
    _ ≤ D * J * (N * (ε * ((∑ w, (z 0 w : ℝ)) / (D * J * N)))) :=
        mul_le_mul_of_nonneg_left ex hR.le
    _ = _ := by field_simp

end
