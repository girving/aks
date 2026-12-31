module
/-
  # The AKS Main Theorem: Introspection in a Field

  Introspective numbers (Agrawal, Kayal, Saxena, *PRIMES is in P*, 2004, Definition 4.2),
  stated by evaluation at `r`-th roots of unity in a field `K` of characteristic `p`, as in
  Lenstra's exposition: `Intro K r m` says `(η + a)^m = η^m + a` for every `η` with `η^r = 1`
  and every `a < r`. Closed under products (`intro_mul`), true for `p` (`intro_char`, by the
  Frobenius) and, from `q p`, for `q` (`intro_div`, the Frobenius is injective in a field).

  `∏_{a ∈ S} (X + a)`: distinct sets of `a < p` give distinct polynomials
  (`prodX_injective`), of degree at most `|S|` (`natDegree_prodX_le`).
-/

public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace Uniform

namespace AKSProof

open Polynomial

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- `m` is introspective: `(η + a)^m = η^m + a` for every `r`-th root of unity `η` and `a < r`. -/
def Intro (K : Type*) [Field K] (r m : ℕ) : Prop :=
  ∀ η : K, η ^ r = 1 → ∀ a < r, (η + a) ^ m = η ^ m + a

theorem intro_one (r : ℕ) : Intro K r 1 := by
  intro η _ a _
  simp

theorem intro_mul {r m m' : ℕ} (h : Intro K r m) (h' : Intro K r m') : Intro K r (m * m') := by
  intro η hη a ha
  have hη' : (η ^ m) ^ r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hη, one_pow]
  rw [pow_mul, h η hη a ha, h' _ hη' a ha, pow_mul]

theorem intro_pow {r m : ℕ} (h : Intro K r m) (i : ℕ) : Intro K r (m ^ i) := by
  induction i with
  | zero => simpa using intro_one (K := K) r
  | succ i ih => rw [pow_succ]; exact intro_mul ih h

theorem natCast_pow_char (a : ℕ) : (a : K) ^ p = a := by
  have := map_natCast (frobenius K p) a
  rwa [frobenius_def] at this

theorem intro_char (r : ℕ) : Intro K r p := by
  intro η _ a _
  rw [add_pow_char, natCast_pow_char]

theorem intro_div {r q : ℕ} (h : Intro K r (q * p)) : Intro K r q := by
  intro η hη a ha
  apply frobenius_inj K p
  simp only [frobenius_def]
  rw [← pow_mul, h η hη a ha, add_pow_char, ← pow_mul, natCast_pow_char]

theorem eval_prodX (S : Finset ℕ) (y : K) :
    (∏ a ∈ S, (X + C (a : K))).eval y = ∏ a ∈ S, (y + a) := by
  simp [eval_prod]

theorem natDegree_prodX_le (S : Finset ℕ) : (∏ a ∈ S, (X + C (a : K))).natDegree ≤ S.card := by
  refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun a _ ↦ natDegree_X_add_C _

omit [Fact p.Prime] in
theorem eval_prodX_neg {A B : Finset ℕ} (hB : ∀ b ∈ B, b < p) {a : ℕ} (hap : a < p)
    (haA : a ∈ A) (haB : a ∉ B) :
    (∏ a ∈ A, (X + C (a : K))).eval (-(a : K)) = 0 ∧ (∏ a ∈ B, (X + C (a : K))).eval (-(a : K)) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [eval_prodX]
    exact Finset.prod_eq_zero haA (by ring)
  · rw [eval_prodX, Finset.prod_ne_zero_iff]
    intro b hb hba
    rw [neg_add_eq_sub, sub_eq_zero, CharP.natCast_eq_natCast (R := K) (p := p), Nat.ModEq,
      Nat.mod_eq_of_lt (hB b hb), Nat.mod_eq_of_lt hap] at hba
    exact haB (hba ▸ hb)

omit [Fact p.Prime] in
theorem prodX_injective {S S' : Finset ℕ} (hS : ∀ a ∈ S, a < p) (hS' : ∀ a ∈ S', a < p)
    (h : ∏ a ∈ S, (X + C (a : K)) = ∏ a ∈ S', (X + C (a : K))) : S = S' := by
  by_contra hne
  by_cases hsub : S ⊆ S'
  · obtain ⟨a, haS', haS⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have := eval_prodX_neg (K := K) hS (hS' a haS') haS' haS
    rw [h] at this
    exact this.2 this.1
  · obtain ⟨a, haS, haS'⟩ := Finset.not_subset.mp hsub
    have := eval_prodX_neg (K := K) hS' (hS a haS) haS haS'
    rw [h] at this
    exact this.2 this.1

end AKSProof

end Uniform

end
