module
/-
  # Block Separators on LPS Graphs

  `LPS.halver_window_isSeparator`: the LPS block network cut down to a window, the same network
  as the LPS halver (`LPS.halver_window_isEpsilonHalver`), is a `(γ, ε)`-separator for a rational
  condition on the parameters at the block threshold `γb` (`LPS.RatCond`, the rational form of
  `DampedCond` with `βu ≥ 2√p / (p + 1)`).
-/

public import AKS.Halver.LPS
public import AKS.Separator.BlockPadSep

@[expose] public section

open Finset

namespace LPS

variable {p q : ℕ}

/-- `DampedCond` in rationals for the LPS graph of degree `p + 1`, whose second eigenvalue is at
    most `2√p / (p + 1) ≤ βu`, so `β ^ (2T) ≤ (4p / (p + 1)²) ^ T`. -/
structure RatCond (p : ℕ) (βu ε δ c γ p₀ κ Q : ℚ) (T : ℕ) : Prop where
  hβu : 0 ≤ βu
  hβu2 : 4 * p ≤ βu ^ 2 * (p + 1) ^ 2
  hT : 1 ≤ T
  hκ : 0 < κ
  hQ : δ * ∑ k ∈ range (T - 1), βu ^ (k + 1) ≤ Q
  hp₀ : 0 < p₀
  hp₀γ : p₀ ≤ γ
  hγ : γ ≤ 1 / 2
  hτ : 0 < c - T * δ
  lin0 : (4 * p / (p + 1) ^ 2 : ℚ) ^ T ≤ 4 * ε * (c - T * δ)
  lin1 : (4 * p / (p + 1) ^ 2 : ℚ) ^ T * (1 - p₀) + 4 * ε ^ 2 * p₀ ≤
    4 * ε * (c - T * δ - p₀ + 2 * ε * p₀)
  quad0 : (1 + 1 / κ) * Q ^ 2 + (1 + κ) * (4 * p / (p + 1) ^ 2 : ℚ) ^ T * (p₀ * (1 - p₀)) ≤
    4 * ε * p₀ * (c - δ - p₀) + 4 * ε ^ 2 * p₀ ^ 2
  quad1 : (1 + 1 / κ) * Q ^ 2 + (1 + κ) * (4 * p / (p + 1) ^ 2 : ℚ) ^ T * (γ * (1 - γ)) ≤
    4 * ε * γ * (c - δ - γ) + 4 * ε ^ 2 * γ ^ 2
  convex : (1 + κ) * (4 * p / (p + 1) ^ 2 : ℚ) ^ T ≤ 4 * ε * (1 - ε)

theorem RatCond.toReal {βu ε δ c γ p₀ κ Q : ℚ} {T : ℕ} (H : RatCond p βu ε δ c γ p₀ κ Q T)
    (hδ : 0 ≤ δ) :
    DampedCond (2 * √p / (p + 1)) ε δ c γ p₀ κ Q T := by
  have hB : (2 * √p / (p + 1) : ℝ) ^ (2 * T) = ((4 * p / (p + 1) ^ 2 : ℚ) : ℝ) ^ T := by
    rw [pow_mul, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    push_cast; ring
  have hβ : (2 * √p / (p + 1) : ℝ) ≤ βu := by
    have h0 : (0 : ℝ) ≤ βu := by exact_mod_cast H.hβu
    rw [div_le_iff₀ (by positivity)]
    have h2 : (2 * √p) ^ 2 ≤ ((βu : ℝ) * (p + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), mul_pow]
      exact_mod_cast H.hβu2
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h ↦ Rat.cast_le.mpr h
  refine ⟨H.hT, by exact_mod_cast H.hκ, ?_, by exact_mod_cast H.hp₀, cast H.hp₀γ,
    by simpa using cast H.hγ, by exact_mod_cast H.hτ, ?_, ?_, ?_, ?_, ?_⟩
  · have h := cast H.hQ
    push_cast at h
    refine le_trans ?_ h
    gcongr with k
  all_goals rw [hB]
  · have h := cast H.lin0; push_cast at h ⊢; exact h
  · have h := cast H.lin1; push_cast at h ⊢; exact h
  · have h := cast H.quad0; push_cast at h ⊢; exact h
  · have h := cast H.quad1; push_cast at h ⊢; exact h
  · have h := cast H.convex; push_cast at h ⊢; exact h

/-- The LPS halver cut down to the window `[lo, lo + n)` is a `(γ, ε)`-separator on its `n` wires
    when the damped mixing condition holds at the block threshold
    `γb ≥ γ n / ((p + 1) J (q + 1))`, and the threshold row `h ≥ c (p + 1) J + lo / (q + 1) + 1`
    covers the first `lo + ⌊γ n⌋` wires. -/
theorem halver_window_isSeparator (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime]
    (hq4 : q % 4 = 1) (hpq : p ≠ q) {J a l T : ℕ} (hJ : 0 < J) (hl : p + 1 ≤ 2^l) (ha : J ≤ 2^a)
    {βu ε δ c γ γb p₀ κ Q : ℚ} (hε : 0 < ε) (hδ : (p + 2) / (2 * ((p + 1) * J)) ≤ δ)
    (H : RatCond p βu ε δ c γb p₀ κ Q T) {lo n : ℕ} (hA : lo / (q + 1) + 1 ≤ (p + 1) * J)
    (hn : lo + n + lo = (p + 1) * J * (q + 1))
    (hγb : (γ : ℝ) * n ≤ γb * ((p + 1) * J * (q + 1) : ℕ))
    {h : ℕ} (hh : c * ((p + 1) * J) + ((lo / (q + 1) : ℕ) + 1) ≤ h) (hhR : h ≤ (p + 1) * J)
    (hhn : (q + 1) * h ≤ lo + ⌊(γ : ℝ) * n⌋₊) :
    IsSeparator ((halver hp hp4 hpq J a l T hl ha).window lo n) γ ε := by
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  refine padNet_isSeparator (graph hp hp4 hpq) p.succ_pos hJ (portPerm hp hp4 hpq)
    (fun _ _ ↦ rfl) (blockSorter_monotone hl ha)
    (fun _ hv ↦ runMerger_monotone hl ha fun r s rs e ↦ hv r s rs (by
      unfold rowPerm; exact congrArg _ (Fin.ext e)))
    (spectralGap_graph_le hp hp4 hq4 hpq) (by exact_mod_cast hε) (δ := (δ : ℝ)) ?_ T lo hA
    (H.toReal hδ0) hn ?_ ?_ hhR hhn
  · have h := (Rat.cast_le (K := ℝ)).mpr hδ
    push_cast at h ⊢
    rwa [add_assoc, one_add_one_eq_two]
  · push_cast at hγb ⊢
    linarith
  · have h := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at h ⊢
    linarith

end LPS
