module
/-
  # The AKS Main Theorem in a Field

  `aks_field`: let `K` be a field of characteristic `p`, `ζ ∈ K` a primitive `r`-th root of
  unity, `r < p`, `p ∣ n`, `n` introspective (`Intro K r n`, from the AKS identities), and the
  powers `n^i mod r` distinct for `i ≤ size(n)²`. Then `n` is a power of `p`.

  The argument of Agrawal, Kayal, Saxena, *PRIMES is in P* (2004), Section 4, in Lenstra's form
  (evaluation at roots of unity, no quotient ring), with subsets of `{0, …, t − 2}` in place of
  multisets, which suffices here since every `a < r` is available:

  - `I = {q^i p^j}` (`q = n / p`) is introspective; its residues mod `r` form `T`, `t = |T|`,
    and `t > size(n)²` since the `n^i`, `i ≤ size(n)²`, are distinct mod `r`.
  - Lower bound: `S ↦ ∏_{a ∈ S} (ζ + a)` is injective on subsets of `{0, …, t − 2}`: if two
    products agree, `∏_S (X + a) − ∏_{S'} (X + a)` (degree `< t`) vanishes at the `t` distinct
    `ζ^m`, `m ∈ I`. So there are `2^(t−1)` values.
  - Upper bound: if `n` is not a power of `p`, two of the `(⌊√t⌋ + 1)² > t` numbers
    `q^i p^j ≤ n^⌊√t⌋`, `i, j ≤ ⌊√t⌋`, differ but agree mod `r`, `m₁ > m₂`; every value is a
    root of `Y^{m₁} − Y^{m₂}`, so `2^(t−1) ≤ m₁ ≤ n^⌊√t⌋ < 2^(size(n) ⌊√t⌋) ≤ 2^(t−1)`.
-/

public import AKS.Uniform.AKSIntro
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size

@[expose] public section

namespace Uniform

namespace AKSProof

open Polynomial

/-- Equal products `q^i p^j = q^{i'} p^{j'}` with `(i, j) ≠ (i', j')` make `n = q p` a power
    of the prime `p`. -/
theorem pow_of_eq {p q n : ℕ} (hp : p.Prime) (hqn : q * p = n) (hn : 0 < n) {i j i' j' : ℕ}
    (hne : (i, j) ≠ (i', j')) (h : q ^ i * p ^ j = q ^ i' * p ^ j') : ∃ e, n = p ^ e := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have key : ∀ {i j i' j' : ℕ}, i < i' → q ^ i * p ^ j = q ^ i' * p ^ j' → ∃ e, n = p ^ e := by
    intro i j i' j' hlt h
    have h2 : p ^ j = q ^ (i' - i) * p ^ j' := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hq i)
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
    have hdvd : q ∣ p ^ j := h2 ▸ Dvd.dvd.mul_right (dvd_pow_self q (by omega)) _
    obtain ⟨e, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact ⟨e + 1, by rw [← hqn, pow_succ]⟩
  rcases lt_trichotomy i i' with hlt | rfl | hgt
  · exact key hlt h
  · have h1 := Nat.eq_of_mul_eq_mul_left (pow_pos hq i) h
    have h2 := Nat.pow_right_injective hp.two_le h1
    exact absurd (by rw [h2]) hne
  · exact key hgt h.symm

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem aks_field {ζ : K} {r n : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r) (hrp : r < p)
    (hpn : p ∣ n) (hn2 : 2 ≤ n) (hn : Intro K r n)
    (hord : ∀ i j, i < j → j ≤ n.size ^ 2 → (n : ZMod r) ^ i ≠ (n : ZMod r) ^ j) :
    ∃ e, n = p ^ e := by
  classical
  have : NeZero r := ⟨by omega⟩
  have hp : p.Prime := Fact.out
  obtain ⟨q, hqn⟩ : ∃ q, q * p = n := ⟨n / p, Nat.div_mul_cancel hpn⟩
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hq : Intro K r q := intro_div (hqn ▸ hn)
  have hI : ∀ i j, Intro K r (q ^ i * p ^ j) := fun i j ↦
    intro_mul (intro_pow hq i) (intro_pow (intro_char r) j)
  have hζr : ζ ^ r = 1 := hζ.pow_eq_one
  have hζm : ∀ m : ℕ, ζ ^ m = ζ ^ (m : ZMod r).val := by
    intro m
    rw [ZMod.val_natCast]
    conv_lhs => rw [← Nat.div_add_mod m r, pow_add, pow_mul, hζr, one_pow, one_mul]
  set T : Finset (ZMod r) := Finset.univ.filter
    (fun x ↦ ∃ i j, x = ((q ^ i * p ^ j : ℕ) : ZMod r)) with hT
  set t := T.card with ht_def
  have htr : t ≤ r := (Finset.card_le_univ T).trans (ZMod.card r).le
  have hst : n.size ^ 2 < t := by
    have hmaps : ∀ i ∈ Finset.range (n.size ^ 2 + 1), (n : ZMod r) ^ i ∈ T := by
      intro i _
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, i, by rw [← hqn]; push_cast; rw [mul_pow]⟩
    have hinj : Set.InjOn (fun i ↦ (n : ZMod r) ^ i) (Finset.range (n.size ^ 2 + 1)) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hord i j h (by omega))
      · exact h
      · exact absurd hij.symm (hord j i h (by omega))
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa using this
  have hval : ∀ S : Finset ℕ, (∀ a ∈ S, a < r) → ∀ i j,
      (∏ a ∈ S, (ζ + (a : K))) ^ (q ^ i * p ^ j) = ∏ a ∈ S, (ζ ^ (q ^ i * p ^ j) + a) := by
    intro S hS i j
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun a ha ↦ hI i j ζ hζr a (hS a ha)
  set U := (Finset.range (t - 1)).powerset with hU
  have hUr : ∀ S ∈ U, ∀ a ∈ S, a < r := by
    intro S hS a ha
    have := Finset.mem_range.mp (Finset.mem_powerset.mp hS ha)
    omega
  have hUc : ∀ S ∈ U, S.card ≤ t - 1 := by
    intro S hS
    simpa using Finset.card_le_card (Finset.mem_powerset.mp hS)
  have hinjU : Set.InjOn (fun S : Finset ℕ ↦ ∏ a ∈ S, (ζ + (a : K))) U := by
    intro S hS S' hS' hSS
    simp only at hSS
    apply prodX_injective (K := K) (p := p) (fun a ha ↦ (hUr S hS a ha).trans hrp)
      (fun a ha ↦ (hUr S' hS' a ha).trans hrp)
    by_contra hD
    set D := (∏ a ∈ S, (X + C (a : K))) - ∏ a ∈ S', (X + C (a : K)) with hD_def
    have hD0 : D ≠ 0 := sub_ne_zero.mpr hD
    have hroots : (T.image (fun x : ZMod r ↦ ζ ^ x.val)).val ⊆ D.roots := by
      intro y hy
      rw [Finset.mem_val, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨i, j, rfl⟩ := hx
      rw [mem_roots hD0, IsRoot, hD_def, eval_sub, eval_prodX, eval_prodX, ← hζm,
        ← hval S (hUr S hS) i j, ← hval S' (hUr S' hS') i j, hSS, sub_self]
    have hcard := card_le_degree_of_subset_roots hroots
    rw [Finset.card_image_of_injOn] at hcard
    · have h1 : D.natDegree ≤ t - 1 :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_prodX_le S).trans (hUc S hS))
          ((natDegree_prodX_le S').trans (hUc S' hS')))
      omega
    · intro x _ y _ hxy
      exact ZMod.val_injective r (hζ.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) hxy)
  have hbound : ∀ m₁ m₂ : ℕ, m₂ < m₁ → (∀ S ∈ U,
      (∏ a ∈ S, (ζ + (a : K))) ^ m₁ = (∏ a ∈ S, (ζ + (a : K))) ^ m₂) → 2 ^ (t - 1) ≤ m₁ := by
    intro m₁ m₂ hlt hroot
    set P : K[X] := X ^ m₁ - X ^ m₂ with hP
    have hPdeg : P.natDegree = m₁ := by
      rw [hP, natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hlt]
    have hP0 : P ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hPdeg
      omega
    have hsub : (U.image (fun S : Finset ℕ ↦ ∏ a ∈ S, (ζ + (a : K)))).val ⊆ P.roots := by
      intro y hy
      rw [Finset.mem_val, Finset.mem_image] at hy
      obtain ⟨S, hS, rfl⟩ := hy
      rw [mem_roots hP0, IsRoot, hP, eval_sub, eval_pow, eval_pow, eval_X, hroot S hS, sub_self]
    have := card_le_degree_of_subset_roots hsub
    rwa [Finset.card_image_of_injOn hinjU, hU, Finset.card_powerset, Finset.card_range,
      hPdeg] at this
  by_contra hnot
  push Not at hnot
  set k := Nat.sqrt t with hk_def
  have hk : t < (k + 1) * (k + 1) := Nat.lt_succ_sqrt t
  obtain ⟨⟨i, j⟩, hij, ⟨i', j'⟩, hij', hne, hres⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (k + 1) ×ˢ Finset.range (k + 1)) (t := T)
    (f := fun ij : ℕ × ℕ ↦ ((q ^ ij.1 * p ^ ij.2 : ℕ) : ZMod r)) (by simpa using hk) (by
      intro ij _
      simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨ij.1, ij.2, rfl⟩)
  simp only [Finset.mem_product, Finset.mem_range] at hij hij'
  simp only at hres
  have hmne : q ^ i * p ^ j ≠ q ^ i' * p ^ j' := fun h ↦ by
    obtain ⟨e, he⟩ := pow_of_eq hp hqn (by omega) hne h
    exact hnot e he
  have hle : ∀ i j, i ≤ k → j ≤ k → q ^ i * p ^ j ≤ n ^ k := by
    intro i j hi hj
    rw [← hqn, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hq0 hi) (Nat.pow_le_pow_right hp.pos hj)
  have hrootI : ∀ S ∈ U, (∏ a ∈ S, (ζ + (a : K))) ^ (q ^ i * p ^ j) =
      (∏ a ∈ S, (ζ + (a : K))) ^ (q ^ i' * p ^ j') := by
    intro S hS
    rw [hval S (hUr S hS), hval S (hUr S hS), hζm (q ^ i * p ^ j), hζm (q ^ i' * p ^ j'), hres]
  have h2 : 2 ^ (t - 1) ≤ n ^ k := by
    rcases lt_or_gt_of_ne hmne with h | h
    · exact (hbound _ _ h fun S hS ↦ (hrootI S hS).symm).trans (hle i' j' (by omega) (by omega))
    · exact (hbound _ _ h hrootI).trans (hle i j (by omega) (by omega))
  set s := n.size with hs
  have hss : s * s < t := by rw [← sq]; exact hst
  have hsk : s ≤ k := Nat.le_sqrt.mpr hss.le
  have hkk : k * k ≤ t := Nat.sqrt_le t
  have hs1 : 1 ≤ s := by
    rw [hs, Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]
    omega
  have hk0 : k ≠ 0 := by omega
  have hskt : s * k < t := by
    rcases Nat.lt_or_ge s k with h | h
    · exact (Nat.mul_lt_mul_of_pos_right h (by omega)).trans_le hkk
    · rw [← le_antisymm hsk h]
      exact hss
  have h3 : n ^ k < 2 ^ (s * k) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_size_self n) hk0
  have h4 : 2 ^ (s * k) ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact absurd (h2.trans_lt (h3.trans_le h4)) (lt_irrefl _)

end AKSProof

end Uniform

end
