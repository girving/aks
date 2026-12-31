module
/-
  # The AKS Main Theorem

  `aksCore : AKSCore`: the main theorem of Agrawal, Kayal, Saxena, *PRIMES is in P* (2004),
  Section 4, in the form `AKSSpec.lean` states. Take a prime `p ∣ n`; then `p > r`, so `r ≠ 0`
  in `ZMod p` and the cyclotomic field `K = CyclotomicField r (ZMod p)` (characteristic `p`) has
  a primitive `r`-th root of unity. The identities `PolyId` map along `ZMod n → K` and, evaluated
  at `r`-th roots of unity, make `n` introspective; `n` is a unit mod `r` (its prime factors
  exceed `r`), so `OrdOK` makes the `n^i mod r`, `i ≤ size(n)²`, distinct. `aks_field`
  (`AKSField.lean`) then gives `n = p^e`.

  `aksPrimalityProg`: the AKS test as a `PrimalityProg`, with no hypothesis.
-/

public import AKS.Uniform.AKSField
public import AKS.Uniform.AKSTop
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

namespace Uniform

open Polynomial

/-- The main theorem of AKS (2004), Section 4. -/
theorem aksCore : AKSCore where
  prime_pow := by
    intro n r hn hr ho hbig hid
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hrp : r < p := hbig p hp hpn
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero (r : ZMod p) := ⟨by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)⟩
    have : NeZero r := ⟨by omega⟩
    have : CharP (CyclotomicField r (ZMod p)) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (CyclotomicField r (ZMod p))).injective p
    have hζ := IsCyclotomicExtension.zeta_spec r (ZMod p) (CyclotomicField r (ZMod p))
    have hcop : Nat.Coprime n r := Nat.coprime_of_dvd fun l hl hln hlr ↦
      absurd (Nat.le_of_dvd (by omega) hlr) (by have := hbig l hl hln; omega)
    have hintro : AKSProof.Intro (CyclotomicField r (ZMod p)) r n := by
      intro η hη a ha
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · simp
      have h := Polynomial.map_dvd (ZMod.castHom hpn (CyclotomicField r (ZMod p))) (hid a ha0 ha.le)
      have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (x := η) h (by simp [hη])
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, map_X, map_C,
        eval_sub, eval_pow, eval_add, eval_X, eval_C] at h2
      rw [map_natCast] at h2
      exact sub_eq_zero.mp h2
    have hord : ∀ i j, i < j → j ≤ n.size ^ 2 → (n : ZMod r) ^ i ≠ (n : ZMod r) ^ j := by
      intro i j hij hj heq
      have hu : IsUnit ((n : ZMod r) ^ i) := ((ZMod.isUnit_iff_coprime n r).mpr hcop).pow i
      have h1 : (n : ZMod r) ^ (j - i) = 1 := by
        apply hu.mul_left_cancel
        rw [← pow_add, Nat.add_sub_cancel' hij.le, mul_one, heq]
      have h2 : ((n ^ (j - i) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
        push_cast
        exact h1
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show 1 < r by omega)] at h2
      exact ho (j - i) (by omega) (by omega) h2
    obtain ⟨e, he⟩ := AKSProof.aks_field hζ hr hrp hpn hn hintro hord
    exact ⟨p, e, hp, he⟩

/-- The AKS primality test as a `PrimalityProg`: correct by `aksCore`, polylog cost. -/
def aksPrimalityProg : PrimalityProg := aksPrimality aksCore

end Uniform

end
