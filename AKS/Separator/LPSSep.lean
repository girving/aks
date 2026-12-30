module
/-
  # Block Separators on LPS Graphs

  `LPS.halver_window_isSeparator`: the LPS block network cut down to a window, the same network
  as the LPS halver (`LPS.halver_window_isEpsilonHalver`), is a `(γ, ε)`-separator for a rational
  condition on the parameters at the block threshold `γb`.
-/

public import AKS.Halver.LPS
public import AKS.Separator.BlockPadSep

@[expose] public section

namespace LPS

variable {p q : ℕ}

/-- The LPS halver cut down to the window `[lo, lo + n)` is a `(γ, ε)`-separator on its `n` wires
    when the mixing condition holds at the block threshold `γb ≥ γ n / ((p + 1) J (q + 1))`, and
    the threshold row `h` covers the first `lo + ⌊γ n⌋` wires. -/
theorem halver_window_isSeparator (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime]
    (hq4 : q % 4 = 1) (hpq : p ≠ q) {J a l T : ℕ} (hJ : 0 < J) (hl : p + 1 ≤ 2^l) (ha : J ≤ 2^a)
    {ε γ γb σ : ℚ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hγb0 : 0 < γb) (hγb2 : γb ≤ 1 / 2)
    (hσ : 0 ≤ σ) {lo n : ℕ} (hA : lo / (q + 1) + 1 ≤ (p + 1) * J)
    (hT : (1 - γb) * (4 * p / (p + 1) ^ 2) ^ T + 2 * ε * T * (p + 2) / ((p + 1) * J) +
      4 * ε * ((lo / (q + 1) : ℕ) + 1) / ((p + 1) * J) + 4 * ε * σ ≤ 4 * ε ^ 2 * γb)
    (hn : lo + n + lo = (p + 1) * J * (q + 1))
    (hγb : (γ : ℝ) * n ≤ γb * ((p + 1) * J * (q + 1) : ℕ))
    {h : ℕ} (hh : (γb - σ) * ((p + 1) * J) ≤ h) (hhR : h ≤ (p + 1) * J)
    (hhn : (q + 1) * h ≤ lo + ⌊(γ : ℝ) * n⌋₊) :
    IsSeparator ((halver hp hp4 hpq J a l T hl ha).window lo n) γ ε := by
  refine padNet_isSeparator (graph hp hp4 hpq) p.succ_pos hJ (portPerm hp hp4 hpq)
    (fun _ _ ↦ rfl) (blockSorter_monotone hl ha)
    (fun _ hv ↦ runMerger_monotone hl ha fun r s rs e ↦ hv r s rs (by
      unfold rowPerm; exact congrArg _ (Fin.ext e)))
    (spectralGap_graph_le hp hp4 hq4 hpq) (by exact_mod_cast hε)
    (by simpa using (Rat.cast_le (K := ℝ)).mpr hε2) (γb := (γb : ℝ)) (σ := (σ : ℝ))
    (by exact_mod_cast hγb0) (by simpa using (Rat.cast_le (K := ℝ)).mpr hγb2)
    (by exact_mod_cast hσ) T lo hA ?_ hn ?_ ?_ hhR hhn
  · have h := (Rat.cast_le (K := ℝ)).mpr hT
    push_cast at h ⊢
    rw [pow_mul, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    convert h using 3; ring
  · push_cast at hγb ⊢
    linarith
  · have h := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at h ⊢
    linarith

end LPS
