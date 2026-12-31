module
/-
  # Kronecker Substitution: the Ring `(ZMod n)[X] / (X^r − 1)`

  `toQ n r f`: the image of `f : ℕ[X]` in `AdjoinRoot (X^r − 1 : (ZMod n)[X])`. A reduced
  polynomial (`Red n r`: coefficients below `n`, degree below `r`) is determined by its image
  (`eq_of_toQ_eq`), and `kmul` multiplies reduced polynomials in this ring (`kmul_spec`) when
  `x > (r n)^2`: every coefficient of a product is at most `g(1) h(1) ≤ (r n)^2`, so digits
  never carry.
-/

public import AKS.Uniform.AKSKron
public import AKS.Uniform.AKSSpec
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace Uniform

open Polynomial

/-- The ring `(ZMod n)[X] / (X^r − 1)`. -/
abbrev QR (n r : ℕ) : Type := AdjoinRoot (X ^ r - 1 : (ZMod n)[X])

/-- `f` with coefficients in `ZMod n`, built from its support so that it stays computable
    (`mapZ_eq`: it is `f.map (Nat.castRingHom (ZMod n))`). -/
def mapZ (n : ℕ) (f : ℕ[X]) : (ZMod n)[X] :=
  ⟨⟨f.support.filter (fun i ↦ (f.coeff i : ZMod n) ≠ 0), fun i ↦ (f.coeff i : ZMod n), fun i ↦ by
    simp only [Finset.mem_filter, mem_support_iff, and_iff_right_iff_imp]
    intro h h0; rw [h0, Nat.cast_zero] at h; exact h rfl⟩⟩

theorem mapZ_eq (n : ℕ) (f : ℕ[X]) : mapZ n f = f.map (Nat.castRingHom (ZMod n)) := by
  ext i; rw [coeff_map]; rfl

/-- The image of `f : ℕ[X]` in `(ZMod n)[X] / (X^r − 1)`, as a bare `Quot.mk` so that it stays
    computable (`toQ_def`: it is `AdjoinRoot.mk`). -/
def toQ (n r : ℕ) (f : ℕ[X]) : QR n r := Quot.mk _ (mapZ n f)

theorem toQ_def (n r : ℕ) (f : ℕ[X]) :
    toQ n r f = AdjoinRoot.mk _ (f.map (Nat.castRingHom (ZMod n))) := by
  rw [← mapZ_eq]; rfl

/-- Reduced: coefficients below `n`, degree below `r`. -/
def Red (n r : ℕ) (f : ℕ[X]) : Prop := CoeffLt n f ∧ DegLt r f

variable {n r : ℕ}

theorem toQ_mul (f g : ℕ[X]) : toQ n r (f * g) = toQ n r f * toQ n r g := by
  simp [toQ_def, Polynomial.map_mul]

theorem toQ_add (f g : ℕ[X]) : toQ n r (f + g) = toQ n r f + toQ n r g := by
  simp [toQ_def, Polynomial.map_add]

theorem toQ_pow (f : ℕ[X]) (k : ℕ) : toQ n r (f ^ k) = toQ n r f ^ k := by
  simp [toQ_def, Polynomial.map_pow]

theorem toQ_X_pow_r : toQ n r (X ^ r) = 1 := by
  have h : AdjoinRoot.mk (X ^ r - 1 : (ZMod n)[X]) (X ^ r - 1) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_one, sub_eq_zero] at h
  simpa [toQ_def] using h

theorem toQ_X_pow_mod (k : ℕ) : toQ n r (X ^ (k % r)) = toQ n r (X ^ k) := by
  conv_rhs => rw [← Nat.div_add_mod k r, pow_add, pow_mul, toQ_mul, toQ_pow, toQ_X_pow_r]
  simp

theorem toQ_fold (f : ℕ[X]) : toQ n r (lowP r f + divX^[r] f) = toQ n r f := by
  conv_rhs => rw [split r f]
  rw [toQ_add, toQ_add, toQ_mul, toQ_X_pow_r, one_mul]

theorem map_redP (f : ℕ[X]) :
    (redP r n f).map (Nat.castRingHom (ZMod n)) = (lowP r f).map (Nat.castRingHom (ZMod n)) := by
  ext i
  rw [coeff_map, coeff_map, coeff_redP, coeff_lowP]
  split
  · simp
  · simp

theorem toQ_redP (f : ℕ[X]) : toQ n r (redP r n f) = toQ n r (lowP r f) := by
  rw [toQ_def, toQ_def, map_redP]

theorem lowP_eq_self {f : ℕ[X]} (hd : DegLt r f) : lowP r f = f := by
  ext i; rw [coeff_lowP]; split
  · rfl
  · exact (hd i (by omega)).symm

theorem red_redP (hn : 0 < n) (f : ℕ[X]) : Red n r (redP r n f) :=
  ⟨fun i ↦ by rw [coeff_redP]; split <;> [exact Nat.mod_lt _ hn; exact hn],
    fun i hi ↦ by simp only [coeff_redP, show ¬i < r by omega, ↓reduceIte]⟩

/-- A reduced polynomial is determined by its image. -/
theorem eq_of_toQ_eq (hn : 2 ≤ n) (hr : 1 ≤ r) {g h : ℕ[X]} (hg : Red n r g) (hh : Red n r h)
    (he : toQ n r g = toQ n r h) : g = h := by
  have : Fact (1 < n) := ⟨by omega⟩
  rw [toQ_def, toQ_def, AdjoinRoot.mk_eq_mk] at he
  set φ := Nat.castRingHom (ZMod n)
  have hdeg : (g.map φ - h.map φ).degree < (X ^ r - 1 : (ZMod n)[X]).degree := by
    rw [show (X ^ r - 1 : (ZMod n)[X]) = X ^ r - C 1 by rw [C_1],
      degree_X_pow_sub_C (by omega), degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_map, coeff_map, hg.2 m (by exact_mod_cast hm),
      hh.2 m (by exact_mod_cast hm), sub_self]
  have hm : (X ^ r - 1 : (ZMod n)[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod n) (show r ≠ 0 by omega)
  have h0 : g.map φ - h.map φ = 0 := by
    rw [← (modByMonic_eq_self_iff hm).mpr hdeg, (modByMonic_eq_zero_iff_dvd hm).mpr he]
  ext i
  have hi := congrArg (fun p ↦ p.coeff i) h0
  simp only [coeff_sub, coeff_map, coeff_zero, sub_eq_zero, φ, eq_natCast] at hi
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hg.1 i), Nat.mod_eq_of_lt (hh.1 i)] at hi
  exact hi

theorem degLt_mul (hr : 1 ≤ r) {g h : ℕ[X]} (hg : DegLt r g) (hh : DegLt r h) :
    DegLt (2 * r) (g * h) := by
  have dg : g.natDegree ≤ r - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ hg N (by omega)
  have dh : h.natDegree ≤ r - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ hh N (by omega)
  intro i hi
  apply coeff_eq_zero_of_natDegree_lt
  have := natDegree_mul_le (p := g) (q := h)
  omega

theorem degLt_fold {f : ℕ[X]} (hf : DegLt (2 * r) f) : DegLt r (lowP r f + divX^[r] f) :=
  fun i hi ↦ by
    rw [coeff_add, coeff_lowP, coeff_divX_iter, hf (i + r) (by omega)]
    simp [show ¬i < r by omega]

/-- `kmul` multiplies reduced polynomials mod `(X^r − 1, n)`. -/
theorem kmul_spec {x : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hx : (r * n) ^ 2 < x) {g h : ℕ[X]}
    (hg : Red n r g) (hh : Red n r h) :
    kmul x r n (g.eval x) (h.eval x) =
        (redP r n (lowP r (g * h) + divX^[r] (g * h))).eval x ∧
      Red n r (redP r n (lowP r (g * h) + divX^[r] (g * h))) ∧
      toQ n r (redP r n (lowP r (g * h) + divX^[r] (g * h))) = toQ n r g * toQ n r h := by
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hx
  have h1 : (g * h).eval 1 < x := by
    rw [eval_mul]
    calc g.eval 1 * h.eval 1 ≤ (r * n) * (r * n) :=
          Nat.mul_le_mul (eval_one_le hg.1 hg.2) (eval_one_le hh.1 hh.2)
      _ = (r * n) ^ 2 := (sq _).symm
      _ < x := hx
  have cf : CoeffLt x (g * h) := fun i ↦ lt_of_le_of_lt (coeff_le_eval_one _ i) h1
  have cF : CoeffLt x (lowP r (g * h) + divX^[r] (g * h)) := fun i ↦
    lt_of_le_of_lt (coeff_le_eval_one _ i) (by rw [eval_one_fold]; exact h1)
  have dF := degLt_fold (degLt_mul hr hg.2 hh.2)
  refine ⟨?_, red_redP (by omega) _, ?_⟩
  · rw [kmul, ← eval_mul, kfold_eval cf hx0, kred_eval cF]
  · rw [toQ_redP, lowP_eq_self dF, toQ_fold, toQ_mul]

/-! **The polynomials of the test** -/

/-- `X + a` maps to `X + a`. -/
theorem toQ_X_add_C (a : ℕ) :
    toQ n r (X + C a) = AdjoinRoot.mk (X ^ r - 1 : (ZMod n)[X]) (X + C (a : ZMod n)) := by
  simp [toQ_def]

theorem toQ_X_pow_add_C (k a : ℕ) :
    toQ n r (X ^ k + C a) = AdjoinRoot.mk (X ^ r - 1 : (ZMod n)[X]) (X ^ k + C (a : ZMod n)) := by
  simp [toQ_def]

theorem coeffLt_X_pow_add_C {x k a : ℕ} (ha : a + 1 < x) : CoeffLt x (X ^ k + C a) := fun i ↦ by
  rw [coeff_add, coeff_X_pow, coeff_C]
  split_ifs <;> omega

theorem degLt_X_pow_add_C {k a : ℕ} (hk : k < r) : DegLt r (X ^ k + C a) := fun i hi ↦ by
  rw [coeff_add, coeff_X_pow, coeff_C]
  simp [show i ≠ k by omega, show i ≠ 0 by omega]

/-- The identity as an equation of reduced forms: `t` is the reduced `(X + a)^n`, `u` the
    reduced `X^{n mod r} + a`. -/
theorem polyId_iff (hn : 2 ≤ n) (hr : 1 ≤ r) {a : ℕ} {t u : ℕ[X]} (ht : Red n r t)
    (hu : Red n r u) (htq : toQ n r t = toQ n r (X + C a) ^ n)
    (huq : toQ n r u = toQ n r (X ^ (n % r) + C a)) : PolyId n r a ↔ t = u := by
  rw [PolyId, ← AdjoinRoot.mk_eq_mk, map_pow, ← toQ_X_add_C, ← toQ_X_pow_add_C, ← htq,
    toQ_add, ← toQ_X_pow_mod, ← toQ_add, ← huq]
  exact ⟨eq_of_toQ_eq hn hr ht hu, fun h ↦ by rw [h]⟩

end Uniform

end
