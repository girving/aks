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
  - `RegularGraph.l2_dev_le`: the deviation from the mean after `t` rounds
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

/-- After `t` rounds the deviation from the mean `p` is at most `β ^ t` times the initial one,
    plus each round's rounding error damped by the later rounds. -/
theorem RegularGraph.l2_dev_le (G : RegularGraph N d) (hd : 0 < d) {β δ p : ℝ}
    (hβ : spectralGap G ≤ β) (hδ : 0 ≤ δ) (x : ℕ → Fin N → ℝ)
    (mean : ∀ t, ∑ v, x t v = N * p) (step : ∀ t v, |x (t + 1) v - G.avg (x t) v| ≤ δ) (t : ℕ) :
    l2 (fun v ↦ x t v - p) ≤
      β ^ t * l2 (fun v ↦ x 0 v - p) + δ * √N * ∑ k ∈ range t, β ^ k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hβ0 : 0 ≤ β := (spectralGap_nonneg G).trans hβ
    have h0 : ∑ v, (x t v - p) = 0 := by
      rw [sum_sub_distrib, mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
    have e : (fun v ↦ x (t + 1) v - p) =
        fun v ↦ G.avg (fun v ↦ x t v - p) v + (x (t + 1) v - G.avg (x t) v) := by
      funext v
      have := congrFun (G.avg_add_const hd (x t) (-p)) v
      simp only [← sub_eq_add_neg] at this
      rw [this]; ring
    have hs : ∑ k ∈ range (t + 1), β ^ k = 1 + β * ∑ k ∈ range t, β ^ k := by
      rw [sum_range_succ', mul_sum, pow_zero]
      simp only [pow_succ']
      ring
    rw [e, hs]
    calc _ ≤ l2 (G.avg fun v ↦ x t v - p) + l2 (fun v ↦ x (t + 1) v - G.avg (x t) v) :=
          l2_add_le _ _
      _ ≤ β * l2 (fun v ↦ x t v - p) + δ * √N :=
          add_le_add (G.l2_avg_le hβ _ h0) (l2_le_const hδ (step t))
      _ ≤ β * (β ^ t * l2 (fun v ↦ x 0 v - p) + δ * √N * ∑ k ∈ range t, β ^ k) + δ * √N := by
          gcongr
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
    with shift `T δ`, and the damped bound from `p₀` to `γ`, where `Q` bounds the damped rounding
    and `κ` splits the square of the deviation. -/
structure DampedCond (β ε δ c γ p₀ κ Q : ℝ) (T : ℕ) : Prop where
  hT : 1 ≤ T
  hκ : 0 < κ
  hQ : δ * ∑ k ∈ range (T - 1), β ^ (k + 1) ≤ Q
  hp₀ : 0 < p₀
  hp₀γ : p₀ ≤ γ
  hγ : γ ≤ 1 / 2
  hτ : 0 < c - T * δ
  lin0 : β ^ (2 * T) ≤ 4 * ε * (c - T * δ)
  lin1 : β ^ (2 * T) * (1 - p₀) + 4 * ε ^ 2 * p₀ ≤ 4 * ε * (c - T * δ - p₀ + 2 * ε * p₀)
  quad0 : (1 + 1 / κ) * Q ^ 2 + (1 + κ) * β ^ (2 * T) * (p₀ * (1 - p₀)) ≤
    4 * ε * p₀ * (c - δ - p₀) + 4 * ε ^ 2 * p₀ ^ 2
  quad1 : (1 + 1 / κ) * Q ^ 2 + (1 + κ) * β ^ (2 * T) * (γ * (1 - γ)) ≤
    4 * ε * γ * (c - δ - γ) + 4 * ε ^ 2 * γ ^ 2
  convex : (1 + κ) * β ^ (2 * T) ≤ 4 * ε * (1 - ε)

/-- Densities that follow the walk up to a rounding error `δ` per round, and keep their mean
    `p ≤ γ`, end with excess at most `N ε p` over `c`. -/
theorem RegularGraph.excess_damped_le (G : RegularGraph N d) (hd : 0 < d)
    {β ε δ c γ p₀ κ Q p : ℝ} {T : ℕ} (hβ : spectralGap G ≤ β) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (H : DampedCond β ε δ c γ p₀ κ Q T) (x : ℕ → Fin N → ℝ) (h0 : ∀ w, 0 ≤ x 0 w)
    (h1 : ∀ w, x 0 w ≤ 1) (mean : ∀ t, ∑ w, x t w = N * p) (hp0 : 0 ≤ p) (hpγ : p ≤ γ)
    (step : ∀ t w, |x (t + 1) w - G.avg (x t) w| ≤ δ) :
    ∑ w, max (x T w - c) 0 ≤ N * (ε * p) := by
  have hβ0 : 0 ≤ β := (spectralGap_nonneg G).trans hβ
  set B := β ^ (2 * T) with hB
  have hB0 : 0 ≤ B := by rw [hB, pow_mul]; positivity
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
  rcases le_or_gt p p₀ with hp | hp
  · -- the plain bound, shift `T δ`
    have up : ∀ t w, x (t + 1) w ≤ G.avg (x t) w + δ := fun t w ↦ by
      linarith [(abs_sub_le_iff.mp (step t w)).1]
    have all := iterate_le G.avg G.avg_mono (G.avg_add_const hd) x δ up T
    set τ := c - T * δ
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
    have ex := sum_excess_le (univ : Finset (Fin N)) (G.avg^[T] (x 0)) (μ := p)
      (V := B * (p * (1 - p))) (T * δ - c) hs0
      (by rw [G.sum_avg_iterate hd, mean, card_univ, Fintype.card_fin])
      (by
        rw [card_univ, Fintype.card_fin]
        calc _ ≤ _ := G.walk_variance_le hd hβ (x 0) p (mean 0) T
          _ ≤ B * (N * (p * (1 - p))) := mul_le_mul_of_nonneg_left var hB0
          _ = _ := by ring)
    rw [card_univ, Fintype.card_fin] at ex
    have fin : (B * (p * (1 - p)) + (p + (T * δ - c) + (τ - p + 2 * ε * p)) ^ 2) /
        (4 * (τ - p + 2 * ε * p)) ≤ ε * p := by
      rw [div_le_iff₀ (by positivity)]
      have e : p + (T * δ - c) + (τ - p + 2 * ε * p) = 2 * ε * p := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left key hp0]
    calc ∑ w, max (x T w - c) 0
        ≤ ∑ w, max (G.avg^[T] (x 0) w + (T * δ - c)) 0 :=
          sum_le_sum fun w _ ↦ max_le_max_right 0 (by linarith [all w])
      _ ≤ _ := ex
      _ ≤ _ := mul_le_mul_of_nonneg_left fin hN0
  · -- the damped bound
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by have := H.hT; omega⟩
    set y := G.avg (x T')
    have up : ∀ w, x (T' + 1) w ≤ y w + δ := fun w ↦ by
      linarith [(abs_sub_le_iff.mp (step T' w)).1]
    have ymean : ∑ w, y w = N * p := by rw [G.sum_avg hd, mean]
    have hκ := H.hκ
    have hQ0 : 0 ≤ Q := le_trans (mul_nonneg hδ (sum_nonneg fun k _ ↦ by positivity)) H.hQ
    -- the deviation of `y` in `ℓ²`
    have dev : l2 (fun w ↦ y w - p) ≤ √N * (β ^ (T' + 1) * √(p * (1 - p)) + Q) := by
      have e : (fun w ↦ y w - p) = G.avg (fun w ↦ x T' w - p) := by
        funext w
        have := congrFun (G.avg_add_const hd (x T') (-p)) w
        simp only [← sub_eq_add_neg] at this
        rw [this]
      have h0' : ∑ w, (x T' w - p) = 0 := by
        rw [sum_sub_distrib, mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
      have d0 : l2 (fun w ↦ x 0 w - p) ≤ √N * √(p * (1 - p)) := by
        refine l2_le_of_sq (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt hN0, Real.sq_sqrt (by nlinarith)]
        exact var
      have hT1 : T' + 1 - 1 = T' := rfl
      have hQ := H.hQ
      rw [hT1] at hQ
      have hs : β * ∑ k ∈ range T', β ^ k = ∑ k ∈ range T', β ^ (k + 1) := by
        rw [mul_sum]; simp only [pow_succ']
      rw [e]
      calc l2 (G.avg fun w ↦ x T' w - p) ≤ β * l2 (fun w ↦ x T' w - p) := G.l2_avg_le hβ _ h0'
        _ ≤ β * (β ^ T' * l2 (fun w ↦ x 0 w - p) + δ * √N * ∑ k ∈ range T', β ^ k) :=
            mul_le_mul_of_nonneg_left (G.l2_dev_le hd hβ hδ x mean step T') hβ0
        _ = β ^ (T' + 1) * l2 (fun w ↦ x 0 w - p) + √N * (δ * (β * ∑ k ∈ range T', β ^ k)) := by
            ring
        _ ≤ β ^ (T' + 1) * (√N * √(p * (1 - p))) + √N * Q := by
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
      set u := β ^ (T' + 1) * √(p * (1 - p))
      have hu : u ^ 2 = B * (p * (1 - p)) := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith), hB, ← pow_mul, Nat.mul_comm]
      -- `(u + Q)² ≤ (1 + κ) u² + (1 + 1/κ) Q²`
      have amgm : 2 * u * Q ≤ κ * u ^ 2 + Q ^ 2 / κ := by
        have : 0 ≤ (κ * u - Q) ^ 2 / κ := by positivity
        have e : (κ * u - Q) ^ 2 / κ = κ * u ^ 2 - 2 * u * Q + Q ^ 2 / κ := by
          field_simp; ring
        linarith
      have e : V = (1 + κ) * u ^ 2 + (1 + 1 / κ) * Q ^ 2 := by rw [hu]; ring
      rw [e]
      have : (1 + 1 / κ) * Q ^ 2 = Q ^ 2 + Q ^ 2 / κ := by ring
      nlinarith
    -- the quadratic condition at `p`
    have quad : V ≤ 4 * ε * p * (c - δ - p) + 4 * ε ^ 2 * p ^ 2 := by
      set a := 4 * ε * (1 - ε) - (1 + κ) * B
      set b := (1 + κ) * B - 4 * ε * (c - δ)
      set k := (1 + 1 / κ) * Q ^ 2
      have f : ∀ r, a * r ^ 2 + b * r + k =
          (k + (1 + κ) * B * (r * (1 - r))) - (4 * ε * r * (c - δ - r) + 4 * ε ^ 2 * r ^ 2) :=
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
    have hs0 : 0 < c - δ - p + 2 * ε * p := by
      have : 0 ≤ 4 * ε * p * (c - δ - p + ε * p) := by nlinarith
      have : 0 ≤ c - δ - p + ε * p := by
        by_contra h
        have := mul_neg_of_pos_of_neg (by positivity : 0 < 4 * ε * p) (not_le.mp h)
        linarith
      nlinarith
    have ex := sum_excess_le (univ : Finset (Fin N)) y (μ := p) (V := V) (δ - c) hs0
      (by rw [ymean, card_univ, Fintype.card_fin])
      (by rw [card_univ, Fintype.card_fin]; exact hvar)
    rw [card_univ, Fintype.card_fin] at ex
    have fin : (V + (p + (δ - c) + (c - δ - p + 2 * ε * p)) ^ 2) /
        (4 * (c - δ - p + 2 * ε * p)) ≤ ε * p := by
      rw [div_le_iff₀ (by positivity)]
      have e : p + (δ - c) + (c - δ - p + 2 * ε * p) = 2 * ε * p := by ring
      rw [e]
      nlinarith
    calc ∑ w, max (x (T' + 1) w - c) 0
        ≤ ∑ w, max (y w + (δ - c)) 0 :=
          sum_le_sum fun w _ ↦ max_le_max_right 0 (by linarith [up w])
      _ ≤ _ := ex
      _ ≤ _ := mul_le_mul_of_nonneg_left fin hN0

end
