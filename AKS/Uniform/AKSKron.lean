module
/-
  # Kronecker Substitution: Digits

  A polynomial `f : ℕ[X]` whose coefficients are below `x` is the number `f.eval x`, and its
  coefficients are that number's base-`x` digits (`digit_eq`). `lowP m f` keeps the
  coefficients below `X^m`; `f = lowP m f + X^m · divX^[m] f` (`split`), so
  `f.eval x % x^m` and `f.eval x / x^m` are the two parts (`eval_mod_pow`, `eval_div_pow`).
  The numeric operations of the AKS program: `kfold` (fold mod `X^r − 1`), `kred` (reduce the
  first `r` digits mod `n`), `kmul` (multiply, fold, reduce).
-/

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace Uniform

open Polynomial

/-- Every coefficient is below `x`. -/
def CoeffLt (x : ℕ) (f : ℕ[X]) : Prop := ∀ i, f.coeff i < x

/-- Every coefficient from `X^m` on is zero. -/
def DegLt (m : ℕ) (f : ℕ[X]) : Prop := ∀ i, m ≤ i → f.coeff i = 0

/-- The polynomial with coefficients `c i` below `X^m`, built from its support so that it
    stays computable (`mkP_eq_sum`: it is `∑ i < m, c i X^i`). -/
def mkP (m : ℕ) (c : ℕ → ℕ) : ℕ[X] :=
  ⟨⟨(Finset.range m).filter (fun i ↦ c i ≠ 0), fun i ↦ if i < m then c i else 0, fun i ↦ by
    by_cases h : i < m <;> simp [h]⟩⟩

/-- The coefficients below `X^m`. -/
def lowP (m : ℕ) (f : ℕ[X]) : ℕ[X] := mkP m f.coeff

/-- The first `r` coefficients, mod `n`. -/
def redP (r n : ℕ) (f : ℕ[X]) : ℕ[X] := mkP r (fun i ↦ f.coeff i % n)

/-- Fold mod `X^r − 1` on numbers: add the high part onto the low part. -/
def kfold (x r Q : ℕ) : ℕ := Q % x ^ r + Q / x ^ r

/-- Reduce the first `r` base-`x` digits mod `n`. -/
def kred (x r n F : ℕ) : ℕ := ∑ k ∈ Finset.range r, F / x ^ k % x % n * x ^ k

/-- Multiply mod `(X^r − 1, n)` on numbers. -/
def kmul (x r n P Q : ℕ) : ℕ := kred x r n (kfold x r (P * Q))

variable {x : ℕ}

theorem coeff_sum_C_mul_X_pow (m : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    (∑ k ∈ Finset.range m, C (c k) * X ^ k : ℕ[X]).coeff i = if i < m then c i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem coeff_mkP (m : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    (mkP m c).coeff i = if i < m then c i else 0 := rfl

theorem mkP_eq_sum (m : ℕ) (c : ℕ → ℕ) : mkP m c = ∑ k ∈ Finset.range m, C (c k) * X ^ k := by
  ext i; rw [coeff_mkP, coeff_sum_C_mul_X_pow]

theorem coeff_lowP (m : ℕ) (f : ℕ[X]) (i : ℕ) :
    (lowP m f).coeff i = if i < m then f.coeff i else 0 := coeff_mkP _ _ _

theorem coeff_redP (r n : ℕ) (f : ℕ[X]) (i : ℕ) :
    (redP r n f).coeff i = if i < r then f.coeff i % n else 0 := coeff_mkP _ _ _

theorem coeff_divX_iter (f : ℕ[X]) : ∀ k i, (divX^[k] f).coeff i = f.coeff (i + k)
  | 0, _ => rfl
  | k + 1, i => by
    rw [Function.iterate_succ_apply', coeff_divX, coeff_divX_iter f k]
    congr 1; omega

/-- `f = lowP m f + X^m · divX^[m] f`. -/
theorem split (m : ℕ) (f : ℕ[X]) : f = lowP m f + X ^ m * divX^[m] f := by
  ext i
  rw [coeff_add, coeff_lowP, coeff_X_pow_mul', coeff_divX_iter]
  by_cases h : i < m
  · simp [h, show ¬m ≤ i by omega]
  · simp only [h, ↓reduceIte, show m ≤ i by omega, zero_add]
    congr 1; omega

theorem eval_divX (f : ℕ[X]) : f.eval x = f.coeff 0 + x * f.divX.eval x := by
  conv_lhs => rw [← divX_mul_X_add f]
  simp only [eval_add, eval_mul, eval_X, eval_C]
  ring

theorem coeffLt_divX {f : ℕ[X]} (h : CoeffLt x f) : CoeffLt x f.divX := fun i ↦ by
  rw [coeff_divX]; exact h _

theorem coeffLt_divX_iter {f : ℕ[X]} (h : CoeffLt x f) (k : ℕ) : CoeffLt x (divX^[k] f) :=
  fun i ↦ by rw [coeff_divX_iter]; exact h _

theorem eval_div_x {f : ℕ[X]} (h : CoeffLt x f) : f.eval x / x = f.divX.eval x := by
  have h0 := h 0
  rw [eval_divX, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0, zero_add]

theorem eval_mod_x {f : ℕ[X]} (h : CoeffLt x f) : f.eval x % x = f.coeff 0 := by
  rw [eval_divX, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0)]

theorem eval_div_pow {f : ℕ[X]} (h : CoeffLt x f) : ∀ k, f.eval x / x ^ k = (divX^[k] f).eval x
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, eval_div_pow h k, eval_div_x (coeffLt_divX_iter h k),
      Function.iterate_succ_apply']

/-- The `k`-th base-`x` digit of `f.eval x` is the `k`-th coefficient. -/
theorem digit_eq {f : ℕ[X]} (h : CoeffLt x f) (k : ℕ) : f.eval x / x ^ k % x = f.coeff k := by
  rw [eval_div_pow h, eval_mod_x (coeffLt_divX_iter h k), coeff_divX_iter, zero_add]

theorem eval_lt {f : ℕ[X]} (h : CoeffLt x f) : ∀ m, DegLt m f → f.eval x < x ^ m := by
  intro m
  induction m generalizing f with
  | zero =>
    intro hd
    have : f = 0 := by ext i; rw [hd i (Nat.zero_le _), coeff_zero]
    subst this; simp
  | succ m ih =>
    intro hd
    have h1 := ih (coeffLt_divX h) fun i hi ↦ by rw [coeff_divX]; exact hd _ (by omega)
    have h0 := h 0
    rw [eval_divX, pow_succ]
    have : x * (f.divX.eval x) + x ≤ x * x ^ m := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    nlinarith

theorem coeffLt_lowP {f : ℕ[X]} (h : CoeffLt x f) (hx : 0 < x) (m : ℕ) : CoeffLt x (lowP m f) :=
  fun i ↦ by rw [coeff_lowP]; split <;> [exact h i; exact hx]

theorem degLt_lowP (m : ℕ) (f : ℕ[X]) : DegLt m (lowP m f) := fun i hi ↦ by
  simp only [coeff_lowP, show ¬i < m by omega, ↓reduceIte]

theorem eval_mod_pow {f : ℕ[X]} (h : CoeffLt x f) (hx : 0 < x) (m : ℕ) :
    f.eval x % x ^ m = (lowP m f).eval x := by
  conv_lhs => rw [split m f]
  rw [eval_add, eval_mul, eval_pow, eval_X, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (eval_lt (coeffLt_lowP h hx m) m (degLt_lowP m f))]

/-- The fold of `f.eval x` is the evaluation of `lowP r f + divX^[r] f`. -/
theorem kfold_eval {f : ℕ[X]} (h : CoeffLt x f) (hx : 0 < x) (r : ℕ) :
    kfold x r (f.eval x) = (lowP r f + divX^[r] f).eval x := by
  rw [kfold, eval_mod_pow h hx, eval_div_pow h, eval_add]

/-- Reducing the digits of `f.eval x` evaluates `redP r n f`. -/
theorem kred_eval {f : ℕ[X]} (h : CoeffLt x f) (r n : ℕ) :
    kred x r n (f.eval x) = (redP r n f).eval x := by
  rw [kred, redP, mkP_eq_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [digit_eq h, eval_mul, eval_C, eval_pow, eval_X]

/-! **Coefficient bounds** -/

theorem coeff_le_eval_one (f : ℕ[X]) (k : ℕ) : f.coeff k ≤ f.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ f.natDegree
  · exact Finset.single_le_sum (f := fun i ↦ f.coeff i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact Nat.zero_le _

theorem eval_one_fold (r : ℕ) (f : ℕ[X]) : (lowP r f + divX^[r] f).eval 1 = f.eval 1 := by
  conv_rhs => rw [split r f]
  simp

theorem eval_one_le {f : ℕ[X]} {r n : ℕ} (hc : CoeffLt n f) (hd : DegLt r f) :
    f.eval 1 ≤ r * n := by
  have hf : f = lowP r f := by
    ext i; rw [coeff_lowP]; split
    · rfl
    · exact hd i (by omega)
  rw [hf, lowP, mkP_eq_sum, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  calc ∑ i ∈ Finset.range r, f.coeff i ≤ ∑ _i ∈ Finset.range r, n :=
        Finset.sum_le_sum fun i _ ↦ (hc i).le
    _ = r * n := by simp

/-- Digits determine the polynomial. -/
theorem eq_of_eval_eq {f g : ℕ[X]} (hf : CoeffLt x f) (hg : CoeffLt x g)
    (h : f.eval x = g.eval x) : f = g := by
  ext k; rw [← digit_eq hf, ← digit_eq hg, h]

end Uniform

end
