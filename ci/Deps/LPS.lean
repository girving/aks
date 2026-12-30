module
/-
  # LPS Ramanujan Graphs: Interface

  **CI stub.** GitHub CI replaces `AKS/Deps/LPS.lean` with this file (`scripts/ci-stub-deps`),
  so that CI need not build the LPS development. The definitions are the same; the results are
  `sorry`. Local builds use the real file.

  The real file is the only file of this library that imports the formalization of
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

theorem exists_isResidue (q : ℕ) [hq : Fact q.Prime] : ∃ n, IsResidue q n := by
  obtain ⟨a, b, h⟩ := ZMod.sq_add_sq q (-1)
  have hq0 : 0 < q := hq.out.pos
  have ha := a.val_lt
  have hb := b.val_lt
  refine ⟨b.val + a.val * q, by nlinarith, ?_⟩
  rw [Nat.add_mul_div_right _ _ hq0, Nat.div_eq_of_lt hb, zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hb, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  linear_combination h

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

/-! **Results** -/

@[expose] public section

namespace LPS

variable {p q : ℕ}

/-- **CI only.** The two results this file takes from the LPS development, stated together so
    that the stub has a single `sorry`. -/
theorem facts :
    (∀ p : ℕ, p.Prime → p % 4 = 1 → (shell p).card = p + 1) ∧
    (∀ (p q : ℕ), p.Prime → p % 4 = 1 → ∀ [Fact q.Prime], q % 4 = 1 → p ≠ q →
      ∀ (μ : ℝ) (f : (Fin 2 → ZMod q) → ℝ), (∀ (c : ZMod q) v, c ≠ 0 → f (c • v) = f v) →
      (∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ f u ≠ f v) →
      (∀ v, v ≠ 0 → ∑ t ∈ shell p, f (matrix q t *ᵥ v) = μ * f v) → |μ| ≤ 2 * √p) := by
  sorry

/-- Jacobi: there are `p + 1` quaternions in the shell, so the graph has degree `p + 1`. -/
theorem card_shell (hp : p.Prime) (hp4 : p % 4 = 1) : (shell p).card = p + 1 :=
  facts.1 p hp hp4

/-- LPS Theorem 4.4. The graph joins each point `v` of the projective line over `ZMod q` to the
    `p + 1` points `matrix q t *ᵥ v`. Its eigenvalues other than the trivial one are at most
    `2 * √p`. A function on the projective line is a function `f` of nonzero vectors that is
    invariant under scaling. -/
theorem eigenvalue_le (hp : p.Prime) (hp4 : p % 4 = 1) [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (hpq : p ≠ q) {μ : ℝ} {f : (Fin 2 → ZMod q) → ℝ}
    (scale : ∀ (c : ZMod q) v, c ≠ 0 → f (c • v) = f v)
    (nonconst : ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ f u ≠ f v)
    (eigen : ∀ v, v ≠ 0 → ∑ t ∈ shell p, f (matrix q t *ᵥ v) = μ * f v) :
    |μ| ≤ 2 * √p :=
  facts.2 p q hp hp4 hq4 hpq μ f scale nonconst eigen

end LPS

end
