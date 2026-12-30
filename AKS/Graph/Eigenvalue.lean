module
/-
  # Spectral Gap from Eigenvalue Bounds

  `spectralGap_le_of_eigenvalue`: if every eigenvalue of the (unnormalized) adjacency operator
  with a nonconstant eigenfunction is at most `β` in absolute value, then `spectralGap G ≤ β / d`.
  This is the spectral theorem for `G.walkCLM - meanCLM n`.
-/

public import AKS.Graph.Square
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-- If the eigenvalues of a symmetric operator are at most `c` in absolute value, so is its norm. -/
theorem norm_le_of_eigenvalue {n : ℕ} {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT : IsSelfAdjoint T) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (μ : ℝ) f, f ≠ 0 → T f = μ • f → |μ| ≤ c) : ‖T‖ ≤ c := by
  have hs : (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let b := hs.eigenvectorBasis hn
  have he : ∀ i, |hs.eigenvalues hn i| ≤ c := fun i ↦
    h _ (b i) (b.orthonormal.ne_zero i) (hs.apply_eigenvectorBasis hn i)
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun f ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← b.repr.norm_map (T f), ← b.repr.norm_map f, mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have e : b.repr (T f) i = hs.eigenvalues hn i * b.repr f i :=
    hs.eigenvectorBasis_apply_self_apply hn f i
  rw [e, norm_mul, mul_pow, Real.norm_eq_abs]
  gcongr
  exact he i

theorem spectralGap_le_of_eigenvalue {n d : ℕ} (G : RegularGraph n d) (hd : 0 < d) {β : ℝ}
    (hβ : 0 ≤ β)
    (h : ∀ (μ : ℝ) (f : Fin n → ℝ), (∃ u v, f u ≠ f v) →
      (∀ v, ∑ i, f (G.neighbor v i) = μ * f v) → |μ| ≤ β) :
    spectralGap G ≤ β / d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsa : IsSelfAdjoint (G.walkCLM - meanCLM n) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (walkCLM_isSelfAdjoint G)).sub
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (meanCLM_isSelfAdjoint n)))
  refine norm_le_of_eigenvalue hsa (by positivity) fun μ f f0 e ↦ ?_
  rcases eq_or_ne μ 0 with rfl | μ0
  · rw [abs_zero]; positivity
  have ev : ∀ v, (∑ i, f (G.neighbor v i)) / d - (∑ j, f j) / n = μ * f v := fun v ↦
    congrArg (fun g : EuclideanSpace ℝ (Fin n) ↦ g v) e
  -- Summing over `v`: the mean of `f` vanishes
  have total : ∑ j, f j = 0 := by
    have s := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦ ev v
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, G.sum_neighbor_eq (fun v ↦ f v),
      ← Finset.mul_sum] at s
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at s
    have hn : (n : ℝ) ≠ 0 := by
      rintro hn
      obtain rfl : n = 0 := by exact_mod_cast hn
      exact f0 (Subsingleton.elim _ _)
    rw [mul_div_cancel_left₀ _ hd'.ne', mul_div_cancel₀ _ hn, sub_self] at s
    exact (mul_eq_zero.mp s.symm).resolve_left μ0
  have b := h (μ * d) f ?_ fun v ↦ ?_
  · rwa [le_div_iff₀ hd', ← abs_of_pos hd', ← abs_mul]
  · by_contra c
    push Not at c
    refine f0 (PiLp.ext fun v ↦ ?_)
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos v).ne'
    have s : ∑ j, f j = n * f v := by
      rw [Finset.sum_congr rfl fun j _ ↦ c j v]
      simp
    rw [total] at s
    exact (mul_eq_zero.mp s.symm).resolve_left hn
  · have := ev v
    rw [total, zero_div, sub_zero, div_eq_iff hd'.ne'] at this
    rw [this]; ring

end
