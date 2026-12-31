module
/-
  # Damped Rounding

  The block network's densities follow the walk up to a rounding error `δ` per round. The
  rounding errors sum to zero, since the network only moves zeros around, so the walk contracts
  each round's error in `ℓ²` by every later round: the errors add up to `δ (β + β² + …)` in `ℓ²`,
  plus the last round's `δ` as a shift, instead of `T δ` as a shift
  (`RegularGraph.excess_shift_le_gen`). Few densities then end above `c`.

  Small densities use the plain bound, since the `ℓ²` bound on the errors does not shrink with
  the density. Between `p₀` and `γ` the condition is a convex quadratic in the density, so it
  holds once it holds at both ends.

  Key results:
  - `l2`: the Euclidean norm of a function on `Fin N`
  - `l2_dev_le`: the deviation from the mean after `t` rounds
  - `RegularGraph.excess_damped_le`: little excess over `c` after `T` rounds
-/

public import AKS.Separator.BlockMixing

@[expose] public section

open Finset BigOperators

variable {N d : ℕ}

/-! **The Euclidean norm** -/

/-- The Euclidean norm of a function on `Fin N`. -/
noncomputable def l2 (f : Fin N → ℝ) : ℝ := √(∑ v, f v ^ 2)

theorem l2_nonneg (f : Fin N → ℝ) : 0 ≤ l2 f := Real.sqrt_nonneg _

theorem l2_sq (f : Fin N → ℝ) : l2 f ^ 2 = ∑ v, f v ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem l2_eq_norm (f : Fin N → ℝ) : l2 f = ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (Fin N))‖ := by
  simp [l2, EuclideanSpace.norm_eq]

theorem l2_add_le (f g : Fin N → ℝ) : l2 (fun v ↦ f v + g v) ≤ l2 f + l2 g := by
  rw [l2_eq_norm, l2_eq_norm, l2_eq_norm]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℝ (Fin N)) (WithLp.toLp 2 g)

theorem l2_le_of_sq {f : Fin N → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∑ v, f v ^ 2 ≤ a ^ 2) :
    l2 f ≤ a :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq ha)

theorem l2_le_const {f : Fin N → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, |f v| ≤ δ) :
    l2 f ≤ δ * √N := by
  refine l2_le_of_sq (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ v, f v ^ 2 ≤ ∑ _v : Fin N, δ ^ 2 := sum_le_sum fun v _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h v) 2
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem RegularGraph.l2_avg_le (G : RegularGraph N d) {β : ℝ} (hβ : spectralGap G ≤ β)
    (f : Fin N → ℝ) (hf : ∑ v, f v = 0) : l2 (G.avg f) ≤ β * l2 f := by
  have hβ0 : 0 ≤ β := (spectralGap_nonneg G).trans hβ
  refine l2_le_of_sq (mul_nonneg hβ0 (l2_nonneg f)) ?_
  rw [mul_pow, l2_sq]
  exact G.sum_avg_sq_le hβ f hf

/-- After `t` rounds the deviation from the mean `p` is at most the product of the gaps times the
    initial one, plus each round's rounding error damped by the later rounds. Round `t` walks on
    `G t`, with gap at most `β t` and rounding error at most `δ t`. -/
theorem l2_dev_le {d : ℕ → ℕ} (G : (t : ℕ) → RegularGraph N (d t))
    (hd : ∀ t, 0 < d t) {β δ : ℕ → ℝ} {p : ℝ} (hβ : ∀ t, spectralGap (G t) ≤ β t)
    (hδ : ∀ t, 0 ≤ δ t) (x : ℕ → Fin N → ℝ) (mean : ∀ t, ∑ v, x t v = N * p)
    (step : ∀ t v, |x (t + 1) v - (G t).avg (x t) v| ≤ δ t) (t : ℕ) :
    l2 (fun v ↦ x t v - p) ≤ (∏ s ∈ range t, β s) * l2 (fun v ↦ x 0 v - p) +
      √N * ∑ k ∈ range t, δ k * ∏ s ∈ Ico (k + 1) t, β s := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hβ0 : 0 ≤ β t := (spectralGap_nonneg (G t)).trans (hβ t)
    have h0 : ∑ v, (x t v - p) = 0 := by
      rw [sum_sub_distrib, mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
    have e : (fun v ↦ x (t + 1) v - p) =
        fun v ↦ (G t).avg (fun v ↦ x t v - p) v + (x (t + 1) v - (G t).avg (x t) v) := by
      funext v
      have := congrFun ((G t).avg_add_const (hd t) (x t) (-p)) v
      simp only [← sub_eq_add_neg] at this
      rw [this]; ring
    have hs : ∑ k ∈ range (t + 1), δ k * ∏ s ∈ Ico (k + 1) (t + 1), β s =
        (∑ k ∈ range t, δ k * ∏ s ∈ Ico (k + 1) t, β s) * β t + δ t := by
      rw [sum_range_succ, Ico_self, prod_empty, mul_one, sum_mul]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_range.mp hk)), mul_assoc]
    rw [e, hs, prod_range_succ]
    calc _ ≤ l2 ((G t).avg fun v ↦ x t v - p) +
          l2 (fun v ↦ x (t + 1) v - (G t).avg (x t) v) := l2_add_le _ _
      _ ≤ β t * l2 (fun v ↦ x t v - p) + δ t * √N :=
          add_le_add ((G t).l2_avg_le (hβ t) _ h0) (l2_le_const (hδ t) (step t))
      _ ≤ β t * ((∏ s ∈ range t, β s) * l2 (fun v ↦ x 0 v - p) +
          √N * ∑ k ∈ range t, δ k * ∏ s ∈ Ico (k + 1) t, β s) + δ t * √N := by gcongr
      _ = _ := by ring

/-- The walk alone: round `t` averages over `G t`. -/
noncomputable def walkSeq {d : ℕ → ℕ} (G : (t : ℕ) → RegularGraph N (d t)) (f : Fin N → ℝ) :
    ℕ → Fin N → ℝ
  | 0 => f
  | t + 1 => (G t).avg (walkSeq G f t)

theorem walkSeq_ge {d : ℕ → ℕ} (G : (t : ℕ) → RegularGraph N (d t)) (hd : ∀ t, 0 < d t)
    {δ : ℕ → ℝ} (x : ℕ → Fin N → ℝ) (up : ∀ t w, x (t + 1) w ≤ (G t).avg (x t) w + δ t)
    (T : ℕ) (w : Fin N) : x T w ≤ walkSeq G (x 0) T w + ∑ t ∈ range T, δ t := by
  induction T generalizing w with
  | zero => simp [walkSeq]
  | succ T ih =>
    have h : (G T).avg (x T) w ≤
        (G T).avg (fun i ↦ walkSeq G (x 0) T i + ∑ t ∈ range T, δ t) w :=
      (G T).avg_mono (fun i ↦ ih i) w
    rw [(G T).avg_add_const (hd T)] at h
    rw [sum_range_succ, walkSeq]
    linarith [up T w]

theorem sum_walkSeq {d : ℕ → ℕ} (G : (t : ℕ) → RegularGraph N (d t)) (hd : ∀ t, 0 < d t)
    (f : Fin N → ℝ) (t : ℕ) : ∑ v, walkSeq G f t v = ∑ v, f v := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walkSeq, (G t).sum_avg (hd t), ih]

theorem l2_walkSeq_le {d : ℕ → ℕ} (G : (t : ℕ) → RegularGraph N (d t)) (hd : ∀ t, 0 < d t)
    {β : ℕ → ℝ} (hβ : ∀ t, spectralGap (G t) ≤ β t) (f : Fin N → ℝ) (p : ℝ)
    (hf : ∑ v, f v = N * p) (t : ℕ) :
    l2 (fun v ↦ walkSeq G f t v - p) ≤ (∏ s ∈ range t, β s) * l2 (fun v ↦ f v - p) := by
  induction t with
  | zero => simp [walkSeq]
  | succ t ih =>
    have hβ0 : 0 ≤ β t := (spectralGap_nonneg (G t)).trans (hβ t)
    have h0 : ∑ v, (walkSeq G f t v - p) = 0 := by
      rw [sum_sub_distrib, sum_walkSeq G hd, hf, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_self]
    have e : (fun v ↦ walkSeq G f (t + 1) v - p) = (G t).avg (fun v ↦ walkSeq G f t v - p) := by
      funext v
      have := congrFun ((G t).avg_add_const (hd t) (walkSeq G f t) (-p)) v
      simp only [← sub_eq_add_neg] at this
      rw [walkSeq, this]
    rw [e, prod_range_succ]
    calc _ ≤ β t * l2 (fun v ↦ walkSeq G f t v - p) := (G t).l2_avg_le (hβ t) _ h0
      _ ≤ β t * ((∏ s ∈ range t, β s) * l2 (fun v ↦ f v - p)) := by gcongr
      _ = _ := by ring

/-! **The excess** -/

/-- A convex quadratic that is nonpositive at both ends of an interval is nonpositive on it. -/
theorem quad_nonpos {a b k p₀ p γ : ℝ} (ha : 0 ≤ a) (h0 : a * p₀ ^ 2 + b * p₀ + k ≤ 0)
    (h1 : a * γ ^ 2 + b * γ + k ≤ 0) (hp0 : p₀ ≤ p) (hpγ : p ≤ γ) (hlt : p₀ < γ) :
    a * p ^ 2 + b * p + k ≤ 0 := by
  have e : (a * p ^ 2 + b * p + k) * (γ - p₀) = (a * p₀ ^ 2 + b * p₀ + k) * (γ - p) +
      (a * γ ^ 2 + b * γ + k) * (p - p₀) - a * ((p - p₀) * (γ - p)) * (γ - p₀) := by ring
  have m := mul_nonneg (mul_nonneg ha (mul_nonneg (sub_nonneg.2 hp0) (sub_nonneg.2 hpγ)))
    (sub_nonneg.2 hlt.le)
  have m0 := mul_le_mul_of_nonneg_right h0 (sub_nonneg.2 hpγ)
  have m1 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hp0)
  rw [zero_mul] at m0 m1
  have : (a * p ^ 2 + b * p + k) * (γ - p₀) ≤ 0 := by rw [e]; linarith
  by_contra hc
  exact absurd this (not_le.mpr (mul_pos (not_le.mp hc) (sub_pos.2 hlt)))

/-- The conditions of `RegularGraph.excess_damped_le`: the plain bound below the density `p₀`,
    with shift `Δ`, and the damped bound from `p₀` to `γ`. `B` bounds the square of the product
    of the gaps, `Δ` the sum of the rounding errors, `δL` the last one, `Q` the damped rounding,
    and `κ` splits the square of the deviation. -/
structure DampedCond (ε c γ p₀ κ B Q Δ δL : ℝ) : Prop where
  hκ : 0 < κ
  hp₀ : 0 < p₀
  hp₀γ : p₀ ≤ γ
  hγ : γ ≤ 1 / 2
  hτ : 0 < c - Δ
  lin0 : B ≤ 4 * ε * (c - Δ)
  lin1 : B * (1 - p₀) + 4 * ε ^ 2 * p₀ ≤ 4 * ε * (c - Δ - p₀ + 2 * ε * p₀)
  quad0 : (1 + 1 / κ) * Q ^ 2 + (1 + κ) * B * (p₀ * (1 - p₀)) ≤
    4 * ε * p₀ * (c - δL - p₀) + 4 * ε ^ 2 * p₀ ^ 2
  quad1 : (1 + 1 / κ) * Q ^ 2 + (1 + κ) * B * (γ * (1 - γ)) ≤
    4 * ε * γ * (c - δL - γ) + 4 * ε ^ 2 * γ ^ 2
  convex : (1 + κ) * B ≤ 4 * ε * (1 - ε)

/-- Densities that follow the walk up to a rounding error `δ t` in round `t`, on the graph `G t`
    with gap at most `β t`, and keep their mean `p ≤ γ`, end with excess at most `N ε p` over `c`
    after `T ≥ 1` rounds. -/
theorem RegularGraph.excess_damped_le {d : ℕ → ℕ} (G : (t : ℕ) → RegularGraph N (d t))
    (hd : ∀ t, 0 < d t) {β δ : ℕ → ℝ} {ε c γ p₀ κ B Q Δ δL p : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hβ : ∀ t, spectralGap (G t) ≤ β t) (hε : 0 < ε) (hδ : ∀ t, 0 ≤ δ t)
    (hB : (∏ t ∈ range T, β t) ^ 2 ≤ B) (hΔ : ∑ t ∈ range T, δ t ≤ Δ) (hδL : δ (T - 1) ≤ δL)
    (hQ : ∑ k ∈ range (T - 1), δ k * ∏ s ∈ Ico (k + 1) T, β s ≤ Q)
    (H : DampedCond ε c γ p₀ κ B Q Δ δL) (x : ℕ → Fin N → ℝ) (h0 : ∀ w, 0 ≤ x 0 w)
    (h1 : ∀ w, x 0 w ≤ 1) (mean : ∀ t, ∑ w, x t w = N * p) (hp0 : 0 ≤ p) (hpγ : p ≤ γ)
    (step : ∀ t w, |x (t + 1) w - (G t).avg (x t) w| ≤ δ t) :
    ∑ w, max (x T w - c) 0 ≤ N * (ε * p) := by
  have hβ0 : ∀ t, 0 ≤ β t := fun t ↦ (spectralGap_nonneg (G t)).trans (hβ t)
  set P₀ := ∏ t ∈ range T, β t with hP
  have hP0 : 0 ≤ P₀ := prod_nonneg fun t _ ↦ hβ0 t
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hB
  have hp1 : p ≤ 1 / 2 := hpγ.trans H.hγ
  have var : ∑ w, (x 0 w - p) ^ 2 ≤ N * (p * (1 - p)) := by
    have : ∀ w, (x 0 w - p) ^ 2 ≤ (1 - 2 * p) * x 0 w + p ^ 2 := fun w ↦ by
      linarith [mul_nonneg (h0 w) (sub_nonneg.mpr (h1 w))]
    calc _ ≤ ∑ w, ((1 - 2 * p) * x 0 w + p ^ 2) := sum_le_sum fun w _ ↦ this w
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, mean, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have d0 : l2 (fun w ↦ x 0 w - p) ≤ √N * √(p * (1 - p)) := by
    refine l2_le_of_sq (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hN0, Real.sq_sqrt (by nlinarith)]
    exact var
  rcases le_or_gt p p₀ with hp | hp
  · -- the plain bound, shift `Δ`
    have up : ∀ t w, x (t + 1) w ≤ (G t).avg (x t) w + δ t := fun t w ↦ by
      linarith [(abs_sub_le_iff.mp (step t w)).1]
    set τ := c - Δ
    have hτ := H.hτ
    -- the condition is affine in `p`
    have key : B * (1 - p) + 4 * ε ^ 2 * p ≤ 4 * ε * (τ - p + 2 * ε * p) := by
      have e : (B * (1 - p) + 4 * ε ^ 2 * p - 4 * ε * (τ - p + 2 * ε * p)) * p₀ =
          (B - 4 * ε * τ) * (p₀ - p) +
            (B * (1 - p₀) + 4 * ε ^ 2 * p₀ - 4 * ε * (τ - p₀ + 2 * ε * p₀)) * p := by ring
      have : (B * (1 - p) + 4 * ε ^ 2 * p - 4 * ε * (τ - p + 2 * ε * p)) * p₀ ≤ 0 := by
        rw [e]
        nlinarith [mul_nonneg (sub_nonneg.mpr H.lin0) (sub_nonneg.mpr hp),
          mul_nonneg (sub_nonneg.mpr H.lin1) hp0]
      nlinarith [H.hp₀]
    have hs0 : 0 < τ - p + 2 * ε * p := by
      have e : (τ - p + 2 * ε * p) * p₀ = τ * (p₀ - p) + (τ - p₀ + 2 * ε * p₀) * p := by ring
      have hs1 : 0 < τ - p₀ + 2 * ε * p₀ := by
        have := H.lin1
        have : 0 < 4 * ε ^ 2 * p₀ := by have := H.hp₀; positivity
        have : 0 ≤ B * (1 - p₀) := mul_nonneg hB0 (by linarith [H.hp₀γ, H.hγ])
        nlinarith
      rcases eq_or_lt_of_le hp with h | h
      · rw [h]; exact hs1
      · nlinarith [mul_pos hτ (sub_pos.mpr h), mul_nonneg hs1.le hp0, H.hp₀]
    have wvar : ∑ w, (walkSeq G (x 0) T w - p) ^ 2 ≤ N * (B * (p * (1 - p))) := by
      rw [← l2_sq]
      have l := l2_walkSeq_le G hd hβ (x 0) p (mean 0) T
      have l' : l2 (fun v ↦ walkSeq G (x 0) T v - p) ≤ P₀ * (√N * √(p * (1 - p))) :=
        l.trans (mul_le_mul_of_nonneg_left d0 hP0)
      have sq := pow_le_pow_left₀ (l2_nonneg _) l' 2
      refine sq.trans ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hN0, Real.sq_sqrt (by nlinarith)]
      have : 0 ≤ p * (1 - p) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hB (mul_nonneg hN0 this)]
    have ex := sum_excess_le (univ : Finset (Fin N)) (walkSeq G (x 0) T) (μ := p)
      (V := B * (p * (1 - p))) (Δ - c) hs0
      (by rw [sum_walkSeq G hd, mean, card_univ, Fintype.card_fin])
      (by rw [card_univ, Fintype.card_fin]; exact wvar)
    rw [card_univ, Fintype.card_fin] at ex
    have fin : (B * (p * (1 - p)) + (p + (Δ - c) + (τ - p + 2 * ε * p)) ^ 2) /
        (4 * (τ - p + 2 * ε * p)) ≤ ε * p := by
      rw [div_le_iff₀ (by positivity)]
      have e : p + (Δ - c) + (τ - p + 2 * ε * p) = 2 * ε * p := by ring
      rw [e]
      linarith [mul_le_mul_of_nonneg_left key hp0]
    calc ∑ w, max (x T w - c) 0
        ≤ ∑ w, max (walkSeq G (x 0) T w + (Δ - c)) 0 :=
          sum_le_sum fun w _ ↦ max_le_max_right 0 (by linarith [walkSeq_ge G hd x up T w])
      _ ≤ _ := ex
      _ ≤ _ := mul_le_mul_of_nonneg_left fin hN0
  · -- the damped bound
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    set y := (G T').avg (x T')
    have hδL' : δ T' ≤ δL := hδL
    have up : ∀ w, x (T' + 1) w ≤ y w + δL := fun w ↦ by
      linarith [(abs_sub_le_iff.mp (step T' w)).1]
    have ymean : ∑ w, y w = N * p := by rw [(G T').sum_avg (hd T'), mean]
    have hκ := H.hκ
    have hQ' : ∑ k ∈ range T', δ k * ∏ s ∈ Ico (k + 1) (T' + 1), β s ≤ Q := hQ
    have hQ0 : 0 ≤ Q := le_trans (sum_nonneg fun k _ ↦
      mul_nonneg (hδ k) (prod_nonneg fun s _ ↦ hβ0 s)) hQ'
    -- the deviation of `y` in `ℓ²`
    have dev : l2 (fun w ↦ y w - p) ≤ √N * (P₀ * √(p * (1 - p)) + Q) := by
      have e : (fun w ↦ y w - p) = (G T').avg (fun w ↦ x T' w - p) := by
        funext w
        have := congrFun ((G T').avg_add_const (hd T') (x T') (-p)) w
        simp only [← sub_eq_add_neg] at this
        rw [this]
      have h0' : ∑ w, (x T' w - p) = 0 := by
        rw [sum_sub_distrib, mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
      have hs : (∑ k ∈ range T', δ k * ∏ s ∈ Ico (k + 1) T', β s) * β T' =
          ∑ k ∈ range T', δ k * ∏ s ∈ Ico (k + 1) (T' + 1), β s := by
        rw [sum_mul]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_range.mp hk)), mul_assoc]
      have hp : P₀ = (∏ s ∈ range T', β s) * β T' := by rw [hP, prod_range_succ]
      rw [e]
      calc l2 ((G T').avg fun w ↦ x T' w - p) ≤ β T' * l2 (fun w ↦ x T' w - p) :=
            (G T').l2_avg_le (hβ T') _ h0'
        _ ≤ β T' * ((∏ s ∈ range T', β s) * l2 (fun w ↦ x 0 w - p) +
            √N * ∑ k ∈ range T', δ k * ∏ s ∈ Ico (k + 1) T', β s) :=
            mul_le_mul_of_nonneg_left (l2_dev_le G hd hβ hδ x mean step T') (hβ0 T')
        _ = P₀ * l2 (fun w ↦ x 0 w - p) +
            √N * ((∑ k ∈ range T', δ k * ∏ s ∈ Ico (k + 1) T', β s) * β T') := by
            rw [hp]; ring
        _ ≤ P₀ * (√N * √(p * (1 - p))) + √N * Q := by
            rw [hs]; gcongr
        _ = _ := by ring
    set V := (1 + κ) * B * (p * (1 - p)) + (1 + 1 / κ) * Q ^ 2
    have hvar : ∑ w, (y w - p) ^ 2 ≤ N * V := by
      rw [← l2_sq]
      have hd0 := l2_nonneg (fun w ↦ y w - p)
      have sq := pow_le_pow_left₀ hd0 dev 2
      refine sq.trans ?_
      rw [mul_pow, Real.sq_sqrt hN0]
      refine mul_le_mul_of_nonneg_left ?_ hN0
      set u := P₀ * √(p * (1 - p))
      have hu0 : 0 ≤ u := by positivity
      have hu : u ^ 2 ≤ B * (p * (1 - p)) := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]
        exact mul_le_mul_of_nonneg_right hB (by nlinarith)
      -- `(u + Q)² ≤ (1 + κ) u² + (1 + 1/κ) Q²`
      have amgm : 2 * u * Q ≤ κ * u ^ 2 + Q ^ 2 / κ := by
        have : 0 ≤ (κ * u - Q) ^ 2 / κ := by positivity
        have e : (κ * u - Q) ^ 2 / κ = κ * u ^ 2 - 2 * u * Q + Q ^ 2 / κ := by
          field_simp; ring
        linarith
      have e : (1 + 1 / κ) * Q ^ 2 = Q ^ 2 + Q ^ 2 / κ := by ring
      have m := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 1 + κ)
      linarith
    -- the quadratic condition at `p`
    have quad : V ≤ 4 * ε * p * (c - δL - p) + 4 * ε ^ 2 * p ^ 2 := by
      set a := 4 * ε * (1 - ε) - (1 + κ) * B
      set b := (1 + κ) * B - 4 * ε * (c - δL)
      set k := (1 + 1 / κ) * Q ^ 2
      have f : ∀ r, a * r ^ 2 + b * r + k =
          (k + (1 + κ) * B * (r * (1 - r))) - (4 * ε * r * (c - δL - r) + 4 * ε ^ 2 * r ^ 2) :=
        fun r ↦ by ring
      have q0 := H.quad0
      have q1 := H.quad1
      have g := quad_nonpos (a := a) (b := b) (k := k) (sub_nonneg.mpr H.convex)
        (by rw [f]; linarith) (by rw [f]; linarith) hp.le hpγ (hp.trans_le hpγ)
      rw [f] at g
      have : V = k + (1 + κ) * B * (p * (1 - p)) := by ring
      linarith
    have hp' : 0 < p := H.hp₀.trans hp
    have hV0 : 0 ≤ V := by
      have : 0 ≤ p * (1 - p) := by nlinarith
      positivity
    have hs0 : 0 < c - δL - p + 2 * ε * p := by
      have : 0 ≤ 4 * ε * p * (c - δL - p + ε * p) := by nlinarith
      have : 0 ≤ c - δL - p + ε * p := by
        by_contra h
        have := mul_neg_of_pos_of_neg (by positivity : 0 < 4 * ε * p) (not_le.mp h)
        linarith
      nlinarith
    have ex := sum_excess_le (univ : Finset (Fin N)) y (μ := p) (V := V) (δL - c) hs0
      (by rw [ymean, card_univ, Fintype.card_fin])
      (by rw [card_univ, Fintype.card_fin]; exact hvar)
    rw [card_univ, Fintype.card_fin] at ex
    have fin : (V + (p + (δL - c) + (c - δL - p + 2 * ε * p)) ^ 2) /
        (4 * (c - δL - p + 2 * ε * p)) ≤ ε * p := by
      rw [div_le_iff₀ (by positivity)]
      have e : p + (δL - c) + (c - δL - p + 2 * ε * p) = 2 * ε * p := by ring
      rw [e]
      linarith
    calc ∑ w, max (x (T' + 1) w - c) 0
        ≤ ∑ w, max (y w + (δL - c)) 0 :=
          sum_le_sum fun w _ ↦ max_le_max_right 0 (by linarith [up w])
      _ ≤ _ := ex
      _ ≤ _ := mul_le_mul_of_nonneg_left fin hN0

end
