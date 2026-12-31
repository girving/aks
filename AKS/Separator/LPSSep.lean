module
/-
  # Block Separators on LPS Graphs

  `LPS.sepNet`: the block network on `R` rows and `q + 1` columns whose round `t` walks on the
  LPS graph of degree `p t + 1` (Lubotzky, Phillips and Sarnak 1988), with the run merger for
  `p t + 1` runs. The degree need not divide `R`, and may change from round to round.
  `LPS.sepNet_window_isSeparator`: cut down to a window it is a `(γ, ε)`-separator under a
  rational condition (`LPS.RatCond`, the rational form of `DampedCond` with `βu t ≥ 2√p / (p + 1)`).
-/

public import AKS.Halver.LPS
public import AKS.Separator.BlockPadSep

@[expose] public section

open Finset

/-- `DampedCond` in rationals. -/
structure DampedCondQ (ε c γ p₀ κ B Q Δ δL : ℚ) : Prop where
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

theorem DampedCondQ.toReal {ε c γ p₀ κ B Q Δ δL : ℚ} (H : DampedCondQ ε c γ p₀ κ B Q Δ δL) :
    DampedCond ε c γ p₀ κ B Q Δ δL := by
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h ↦ Rat.cast_le.mpr h
  refine ⟨by exact_mod_cast H.hκ, by exact_mod_cast H.hp₀, cast H.hp₀γ, by simpa using cast H.hγ,
    by exact_mod_cast H.hτ, ?_, ?_, ?_, ?_, ?_⟩
  · have h := cast H.lin0; push_cast at h; exact h
  · have h := cast H.lin1; push_cast at h; exact h
  · have h := cast H.quad0; push_cast at h; exact h
  · have h := cast H.quad1; push_cast at h; exact h
  · have h := cast H.convex; push_cast at h; exact h

/-- `DampedCondQ` at the worst threshold `γ'`, with threshold rounding `sg` and the last condition
    divided by `γ'`: it then holds at every threshold `γ' ≤ γb ≤ 1/2` with less rounding
    (`SepCond.toDamped`). -/
structure SepCond (ε γ' sg p₀ κ B Q Δ δL : ℚ) : Prop where
  hκ : 0 < κ
  hp₀ : 0 < p₀
  hp₀γ : p₀ ≤ γ'
  hτ : 0 < γ' - sg - Δ
  lin0 : B ≤ 4 * ε * (γ' - sg - Δ)
  lin1 : B * (1 - p₀) + 4 * ε ^ 2 * p₀ ≤ 4 * ε * (γ' - sg - Δ - p₀ + 2 * ε * p₀)
  quad0 : (1 + 1 / κ) * Q ^ 2 + (1 + κ) * B * (p₀ * (1 - p₀)) ≤
    4 * ε * p₀ * (γ' - sg - δL - p₀) + 4 * ε ^ 2 * p₀ ^ 2
  quad1 : (1 + 1 / κ) * Q ^ 2 / γ' + (1 + κ) * B * (1 - γ') + 4 * ε * (sg + δL) ≤ 4 * ε ^ 2 * γ'
  convex : (1 + κ) * B ≤ 4 * ε * (1 - ε)

theorem SepCond.toDamped {ε γ' sg p₀ κ B Q Δ δL : ℚ} (H : SepCond ε γ' sg p₀ κ B Q Δ δL)
    (hε : 0 < ε) (hB : 0 ≤ B) {γb sg' Q' Δ' δL' : ℚ} (hγ : γ' ≤ γb) (hγ2 : γb ≤ 1 / 2)
    (hsg : sg' ≤ sg) (hQ0 : 0 ≤ Q') (hQ : Q' ≤ Q) (hΔ : Δ' ≤ Δ) (hδL : δL' ≤ δL) :
    DampedCondQ ε (γb - sg') γb p₀ κ B Q' Δ' δL' := by
  have hγ' : 0 < γ' := H.hp₀.trans_le H.hp₀γ
  have hγb : 0 < γb := hγ'.trans_le hγ
  have hκ1 : 0 < 1 + 1 / κ := by have := H.hκ; positivity
  have hκ2 : 0 ≤ 1 + κ := by linarith [H.hκ]
  have hQ2 : Q' ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
  have h4 : 0 ≤ 4 * ε := by linarith
  refine ⟨H.hκ, H.hp₀, H.hp₀γ.trans hγ, hγ2, by linarith [H.hτ], ?_, ?_, ?_, ?_, H.convex⟩
  · have := mul_le_mul_of_nonneg_left
      (show γ' - sg - Δ ≤ γb - sg' - Δ' by linarith) h4
    linarith [H.lin0]
  · have := mul_le_mul_of_nonneg_left
      (show γ' - sg - Δ - p₀ + 2 * ε * p₀ ≤ γb - sg' - Δ' - p₀ + 2 * ε * p₀ by linarith) h4
    linarith [H.lin1]
  · have m1 := mul_le_mul_of_nonneg_left hQ2 hκ1.le
    have m2 := mul_le_mul_of_nonneg_left
      (show γ' - sg - δL - p₀ ≤ γb - sg' - δL' - p₀ by linarith)
      (show 0 ≤ 4 * ε * p₀ by have := H.hp₀; positivity)
    linarith [H.quad0]
  · -- multiply the divided condition by `γb`; every term is monotone
    set K := (1 + 1 / κ) * Q ^ 2 with hK
    have hK0 : 0 ≤ K / γ' := by positivity
    have k1 : (1 + 1 / κ) * Q' ^ 2 ≤ γb * (K / γ') := by
      have e : K = γ' * (K / γ') := by field_simp
      calc _ ≤ K := mul_le_mul_of_nonneg_left hQ2 hκ1.le
        _ = γ' * (K / γ') := e
        _ ≤ γb * (K / γ') := mul_le_mul_of_nonneg_right hγ hK0
    have k2 : (1 + κ) * B * (1 - γb) ≤ (1 + κ) * B * (1 - γ') :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hκ2 hB)
    have k3 : 4 * ε * (sg' + δL') ≤ 4 * ε * (sg + δL) :=
      mul_le_mul_of_nonneg_left (by linarith) h4
    have k4 : 4 * ε ^ 2 * γ' ≤ 4 * ε ^ 2 * γb := mul_le_mul_of_nonneg_left hγ (by positivity)
    have s : K / γ' + (1 + κ) * B * (1 - γb) + 4 * ε * (sg' + δL') ≤ 4 * ε ^ 2 * γb := by
      linarith [H.quad1]
    have m := mul_le_mul_of_nonneg_left s hγb.le
    have e1 : (1 + κ) * B * (γb * (1 - γb)) = γb * ((1 + κ) * B * (1 - γb)) := by ring
    have e2 : 4 * ε * γb * (γb - sg' - δL' - γb) + 4 * ε ^ 2 * γb ^ 2 =
        γb * (4 * ε ^ 2 * γb) - γb * (4 * ε * (sg' + δL')) := by ring
    rw [e1, e2]
    nlinarith

namespace LPS

/-- The LPS primes of the rounds: round `t` walks on the graph of degree `p t + 1`. -/
structure Primes where
  p : ℕ → ℕ
  hp : ∀ t, (p t).Prime
  hp4 : ∀ t, p t % 4 = 1

namespace Primes

variable (P : Primes)

/-- The square of the product of the gaps `2√p / (p + 1)` of the first `T` rounds. -/
def B (T : ℕ) : ℚ := ∏ t ∈ range T, (4 * P.p t / (P.p t + 1) ^ 2 : ℚ)

/-- Round `t`'s rounding on `R` rows. -/
def dl (R t : ℕ) : ℚ := (P.p t + 2) / (2 * R)

/-- The rounding of the first `T` rounds. -/
def Δ (R T : ℕ) : ℚ := ∑ t ∈ range T, P.dl R t

/-- The rounding of the first `T - 1` rounds, damped by the gaps `βu` of the later rounds. -/
def Q (βu : ℕ → ℚ) (R T : ℕ) : ℚ := ∑ k ∈ range (T - 1), P.dl R k * ∏ s ∈ Ico (k + 1) T, βu s

theorem B_nonneg (T : ℕ) : 0 ≤ P.B T := prod_nonneg fun _ _ ↦ by positivity

theorem dl_nonneg (R t : ℕ) : 0 ≤ P.dl R t := by unfold dl; positivity

theorem dl_anti {R R' : ℕ} (h0 : 0 < R) (h : R ≤ R') (t : ℕ) : P.dl R' t ≤ P.dl R t := by
  unfold dl
  have : (R : ℚ) ≤ R' := by exact_mod_cast h
  have : (0 : ℚ) < R := by exact_mod_cast h0
  gcongr

theorem Δ_anti {R R' : ℕ} (h0 : 0 < R) (h : R ≤ R') (T : ℕ) : P.Δ R' T ≤ P.Δ R T :=
  sum_le_sum fun t _ ↦ P.dl_anti h0 h t

theorem Q_nonneg {βu : ℕ → ℚ} (hβu : ∀ t, 0 ≤ βu t) (R T : ℕ) : 0 ≤ P.Q βu R T :=
  sum_nonneg fun k _ ↦ mul_nonneg (P.dl_nonneg R k) (prod_nonneg fun s _ ↦ hβu s)

theorem Q_anti {βu : ℕ → ℚ} (hβu : ∀ t, 0 ≤ βu t) {R R' : ℕ} (h0 : 0 < R) (h : R ≤ R')
    (T : ℕ) : P.Q βu R' T ≤ P.Q βu R T :=
  sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (P.dl_anti h0 h k)
    (prod_nonneg fun s _ ↦ hβu s)

end Primes

variable {q : ℕ}

/-- The block network on `R` rows and `q + 1` columns with `T` rounds: round `t` reroutes row
    `r` along edge `r % (p t + 1)` of the LPS graph and merges `p t + 1` runs, padded to `2^l t`
    runs of `2^a t`. The first sort is on `2^c ≥ R` wires. -/
def sepNet (P : Primes) [Fact q.Prime] (hpq : ∀ t, P.p t ≠ q) (T R c : ℕ) (hR : R ≤ 2 ^ c)
    (a l : ℕ → ℕ) : ComparatorNetwork (R * (q + 1)) :=
  blockNet (blockSorter R c hR) (fun t ↦ runMerger (P.p t + 1) R (a t) (l t))
    (fun t r ↦ portPerm (P.hp t) (P.hp4 t) (hpq t) ⟨r.val % (P.p t + 1), Nat.mod_lt _ (by omega)⟩)
    T

theorem sepNet_depth_le (P : Primes) [Fact q.Prime] (hpq : ∀ t, P.p t ≠ q) (T R c : ℕ)
    (hR : R ≤ 2 ^ c) (a l : ℕ → ℕ) :
    (sepNet P hpq T R c hR a l).depth ≤
      c * (c + 1) / 2 + ∑ t ∈ range T, (l t * a t + l t * (l t + 1) / 2) :=
  (blockNet_depth_le _ _ _ T).trans (Nat.add_le_add (blockSorter_depth_le hR)
    (sum_le_sum fun _ _ ↦ runMerger_depth_le _ _ _ _))

/-- The rational condition of `sepNet_window_isSeparator`: `βu t` bounds the gap of round `t`,
    and `DampedCond` holds with the rounding of `R` rows. -/
structure RatCond (P : Primes) (βu : ℕ → ℚ) (T R : ℕ) (ε c γ p₀ κ : ℚ) : Prop where
  hβu : ∀ t, 0 ≤ βu t
  hβu2 : ∀ t, 4 * P.p t ≤ βu t ^ 2 * (P.p t + 1) ^ 2
  hT : 1 ≤ T
  H : DampedCondQ ε c γ p₀ κ (P.B T) (P.Q βu R T) (P.Δ R T) (P.dl R (T - 1))

theorem gap_le_βu {p : ℕ} {βu : ℚ} (h0 : 0 ≤ βu) (h2 : 4 * p ≤ βu ^ 2 * (p + 1) ^ 2) :
    (2 * √p / (p + 1) : ℝ) ≤ βu := by
  have h0' : (0 : ℝ) ≤ βu := by exact_mod_cast h0
  rw [div_le_iff₀ (by positivity)]
  have h2' : (2 * √p) ^ 2 ≤ ((βu : ℝ) * (p + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), mul_pow]
    exact_mod_cast h2
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2'

/-- The LPS block network cut down to the window `[lo, lo + n)` is a `(γ, ε)`-separator on its
    `n` wires when the damped mixing condition holds at the block threshold
    `γb ≥ γ n / (R (q + 1))`, and the threshold row `h ≥ c R + lo / (q + 1) + 1` covers the first
    `lo + ⌊γ n⌋` wires. -/
theorem sepNet_window_isSeparator (P : Primes) [Fact q.Prime] (hq4 : q % 4 = 1)
    (hpq : ∀ t, P.p t ≠ q) {T R c : ℕ} (hR : R ≤ 2 ^ c) (hR0 : 0 < R) {a l : ℕ → ℕ}
    (hl : ∀ t, P.p t + 1 ≤ 2 ^ l t) (ha : ∀ t, R ≤ (P.p t + 1) * 2 ^ a t)
    {βu : ℕ → ℚ} {ε cr γ γb p₀ κ : ℚ} (hε : 0 < ε) (H : RatCond P βu T R ε cr γb p₀ κ)
    {lo n : ℕ} (hA : lo / (q + 1) + 1 ≤ R) (hn : lo + n + lo = R * (q + 1))
    (hγb : (γ : ℝ) * n ≤ γb * (R * (q + 1) : ℕ))
    {h : ℕ} (hh : cr * R + ((lo / (q + 1) : ℕ) + 1) ≤ h) (hhR : h ≤ R)
    (hhn : (q + 1) * h ≤ lo + ⌊(γ : ℝ) * n⌋₊) :
    IsSeparator ((sepNet P hpq T R c hR a l).window lo n) γ ε := by
  have hβ0 : ∀ t, (0 : ℝ) ≤ 2 * √(P.p t) / (P.p t + 1) := fun t ↦ by positivity
  have hβu : ∀ t, (2 * √(P.p t) / (P.p t + 1) : ℝ) ≤ βu t := fun t ↦
    gap_le_βu (H.hβu t) (H.hβu2 t)
  refine padNet_isSeparator (fun t ↦ graph (P.hp t) (P.hp4 t) (hpq t)) (fun t ↦ by omega) hR0
    _ (fun _ _ _ ↦ rfl) (blockSorter_monotone hR)
    (fun t _ hv ↦ runMerger_monotone (hl t) (ha t) fun r s rs e ↦ hv r s rs (by
      show portPerm _ _ _ _ = portPerm _ _ _ _
      exact congrArg _ (Fin.ext e)))
    (β := fun t ↦ 2 * √(P.p t) / (P.p t + 1))
    (fun t ↦ spectralGap_graph_le (P.hp t) (P.hp4 t) hq4 (hpq t)) (by exact_mod_cast hε) T lo
    H.hT hA ?_ ?_ ?_ ?_ H.H.toReal hn ?_ ?_ hhR hhn
  · rw [← prod_pow]
    refine le_of_eq ?_
    unfold Primes.B
    push_cast
    refine prod_congr rfl fun t _ ↦ ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  · unfold Primes.Δ Primes.dl
    push_cast
    refine le_of_eq (sum_congr rfl fun t _ ↦ ?_)
    ring
  · unfold Primes.dl
    push_cast
    exact le_of_eq (by ring)
  · unfold Primes.Q Primes.dl
    push_cast
    refine sum_le_sum fun k _ ↦ ?_
    have e : ((P.p k : ℝ) + 1 + 1) = P.p k + 2 := by ring
    rw [e]
    gcongr with s
    exact hβu s
  · push_cast at hγb ⊢
    linarith
  · have h' := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at h' ⊢
    linarith

end LPS
