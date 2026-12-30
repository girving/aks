module
/-
  # LPS Ramanujan Graphs: Interface

  The only file of this library that imports the formalization of
  Lubotzky, Phillips, Sarnak, *Ramanujan graphs* (1988), ported to our Lean version at
  https://github.com/girving/LPS1988Ramanujan-Lean. That import is private: files importing this
  one see the elementary, computable definitions below and never load the LPS proof.

  Key definitions, for primes `p` and `q` that are `1` mod `4`:
  - `LPS.shell p`: the `p + 1` integer quaternions of norm `p` with positive odd real part
  - `LPS.matrix q t`: the matrix over `ZMod q` of a quaternion `t`

  Key results:
  - `LPS.card_shell`: there are `p + 1` of them
  - `LPS.eigenvalue_le`: Theorem 4.4, the bound `2 * √p` for the graph on the projective line
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
import LPS1988.OriginalProof.Section2.ProjectiveLinePaper

open Matrix

@[expose] public section

namespace LPS

/-! **Definitions** -/

/-- Integer quaternions `(a, b, c, d)` of norm `p` with `a` positive and odd. -/
def shell (p : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let r := Finset.Icc (-(p : ℤ)) p
  (r ×ˢ r ×ˢ r ×ˢ r).filter fun t ↦
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = p ∧ 0 < t.1 ∧ t.1 % 2 = 1

/-- `n = x * q + y` encodes a solution of `x ^ 2 + y ^ 2 + 1 = 0` mod `q`. -/
def IsResidue (q n : ℕ) : Prop :=
  n < q ^ 2 ∧ ((n / q : ℕ) : ZMod q) ^ 2 + ((n % q : ℕ) : ZMod q) ^ 2 + 1 = 0

instance (q : ℕ) : DecidablePred (IsResidue q) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

theorem exists_isResidue (q : ℕ) [Fact q.Prime] : ∃ n, IsResidue q n :=
  QEC.Coding.TannerLiftedProduct.exists_lpsResiduePairCandidate q

/-- The least solution of `x ^ 2 + y ^ 2 + 1 = 0` mod `q`, encoded as `x * q + y`. -/
def residue (q : ℕ) [Fact q.Prime] : ℕ := Nat.find (exists_isResidue q)

/-- The matrix of the quaternion `t` mod `q`; its determinant is the norm of `t`. -/
def matrix (q : ℕ) [Fact q.Prime] (t : ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) (ZMod q) :=
  let a : ZMod q := t.1
  let b : ZMod q := t.2.1
  let c : ZMod q := t.2.2.1
  let d : ZMod q := t.2.2.2
  let x : ZMod q := (residue q / q : ℕ)
  let y : ZMod q := (residue q % q : ℕ)
  !![a + b * x + d * y, -b * y + c + d * x;
     -b * y - c + d * x, a - b * x - d * y]

end LPS

end

/-! **Translation to the LPS development** -/

open QEC.Coding.TannerLiftedProduct LPS1988 LPS1988.OriginalProof.Section2
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace LPS

def toQuaternion (t : ℤ × ℤ × ℤ × ℤ) : LPSQuaternion := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

theorem matrix_eq (q : ℕ) [Fact q.Prime] (t : ℤ × ℤ × ℤ × ℤ) :
    matrix q t = lpsQuaternionMatrix q (toQuaternion t) := rfl

theorem mem_shell {p : ℕ} (hp : 0 < p) (t : ℤ × ℤ × ℤ × ℤ) :
    t ∈ shell p ↔ toQuaternion t ∈ lpsQuaternionShell p := by
  rw [mem_lpsQuaternionShell_iff hp]
  simp only [shell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h, ha, ho⟩
    exact ⟨h, ha, Int.odd_iff.mpr ho⟩
  · rintro h
    have b := coordinate_bounds_of_norm hp _ h.1
    simp only [toQuaternion] at b
    exact ⟨by tauto, h.1, h.2.1, Int.odd_iff.mp h.2.2⟩

/-- Our quaternions of norm `p` are the generators of LPS. -/
def shellEquiv {p : ℕ} (hp : 0 < p) : LPSGeneratorIndex p ≃ {t // t ∈ shell p} where
  toFun t := ⟨(t.1.a, t.1.b, t.1.c, t.1.d), (mem_shell hp _).mpr t.2⟩
  invFun t := ⟨toQuaternion t.1, (mem_shell hp _).mp t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem smul_mk_psl {q : ℕ} [Fact q.Prime] (g : PSL(2, ZMod q)) (x : ℙ (ZMod q) (Fin 2 → ZMod q)) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL g • x = g • x := by
  induction g using QuotientGroup.induction_on with
  | H g => induction x using Projectivization.ind with | h v hv => rfl

theorem rep_eq {q : ℕ} [Fact q.Prime] {f : (Fin 2 → ZMod q) → ℝ}
    (scale : ∀ (c : ZMod q) v, c ≠ 0 → f (c • v) = f v) (v : Fin 2 → ZMod q) (hv : v ≠ 0) :
    f (Projectivization.mk (ZMod q) v hv).rep = f v := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod q) v hv
  rw [← hc]
  exact scale c v c.ne_zero

/-- The two cases of LPS have the same translation: `s` applies the conjugate generator. -/
theorem eigenvalue_le_of {p q : ℕ} (hp : 0 < p) [Fact q.Prime]
    {s : LPSGeneratorIndex p → ℙ (ZMod q) (Fin 2 → ZMod q) → ℙ (ZMod q) (Fin 2 → ZMod q)}
    (h : LabelledRamanujan p (LPSGeneratorIndex p) (ℙ (ZMod q) (Fin 2 → ZMod q)) s)
    (hs : ∀ t v hv, ∃ hw, s t (.mk (ZMod q) v hv) =
      .mk (ZMod q) (lpsQuaternionMatrix q (lpsGeneratorConjEquiv hp t).1 *ᵥ v) hw)
    {μ : ℝ} {f : (Fin 2 → ZMod q) → ℝ} (scale : ∀ (c : ZMod q) v, c ≠ 0 → f (c • v) = f v)
    (nonconst : ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ f u ≠ f v)
    (eigen : ∀ v, v ≠ 0 → ∑ t ∈ shell p, f (matrix q t *ᵥ v) = μ * f v) :
    |μ| ≤ 2 * √p := by
  refine h.spectrum μ (fun x ↦ f x.rep) ?_ fun x ↦ ?_
  · obtain ⟨u, v, hu, hv, n⟩ := nonconst
    exact ⟨.mk _ u hu, .mk _ v hv, by simpa only [rep_eq scale] using n⟩
  · induction x using Projectivization.ind with
    | h v hv =>
      have e : ∀ t, f (s t (.mk (ZMod q) v hv)).rep =
          f (lpsQuaternionMatrix q (lpsGeneratorConjEquiv hp t).1 *ᵥ v) := fun t ↦ by
        obtain ⟨hw, e⟩ := hs t v hv
        rw [e, rep_eq scale]
      simp only [e, rep_eq scale, ← eigen v hv]
      rw [(lpsGeneratorConjEquiv hp).sum_comp (fun t ↦ f (lpsQuaternionMatrix q t.1 *ᵥ v)),
        ← Finset.sum_coe_sort (shell p)]
      exact (shellEquiv hp).sum_comp (fun t ↦ f (matrix q t.1 *ᵥ v))

end LPS

/-! **Results** -/

@[expose] public section

namespace LPS

variable {p q : ℕ}

/-- Jacobi: there are `p + 1` quaternions in the shell, so the graph has degree `p + 1`. -/
theorem card_shell (hp : p.Prime) (hp4 : p % 4 = 1) : (shell p).card = p + 1 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (shellEquiv hp.pos), Fintype.card_coe]
  exact card_lpsQuaternionShell_eq_prime_add_one hp hp4

/-- LPS Theorem 4.4. The graph joins each point `v` of the projective line over `ZMod q` to the
    `p + 1` points `matrix q t *ᵥ v`. Its eigenvalues other than the trivial one are at most
    `2 * √p`. A function on the projective line is a function `f` of nonzero vectors that is
    invariant under scaling. -/
theorem eigenvalue_le (hp : p.Prime) (hp4 : p % 4 = 1) [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (hpq : p ≠ q) {μ : ℝ} {f : (Fin 2 → ZMod q) → ℝ}
    (scale : ∀ (c : ZMod q) v, c ≠ 0 → f (c • v) = f v)
    (nonconst : ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ f u ≠ f v)
    (eigen : ∀ v, v ≠ 0 → ∑ t ∈ shell p, f (matrix q t *ᵥ v) = μ * f v) :
    |μ| ≤ 2 * √p := by
  have h0 : ((p : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq.out hp]
    exact hpq.symm
  rcases legendreSym.eq_one_or_neg_one q h0 with r | r
  · let a : GeneralPSLAll.Parameters p := ⟨hp, hp4, q, hq.out, hq4, r⟩
    refine eigenvalue_le_of hp.pos (projective_line_square a).2 (fun t v hv ↦ ?_)
      scale nonconst eigen
    rw [← GeneralPSLAll.label_conj, ← smul_mk_psl, GeneralPSLAll.toPGL_label]
    exact ⟨_, rfl⟩
  · let a : GeneralPGL.Parameters p := ⟨hp, hp4, q, hq.out, hq4, r⟩
    refine eigenvalue_le_of hp.pos (projective_line_nonsquare a).2 (fun t v hv ↦ ?_)
      scale nonconst eigen
    rw [← GeneralPGL.label_conj]
    exact ⟨_, rfl⟩

end LPS

end
