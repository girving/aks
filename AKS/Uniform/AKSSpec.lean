module
/-
  # The AKS Primality Test: Specification

  The test of Agrawal, Kayal and Saxena, *PRIMES is in P*, Annals of Mathematics 160 (2004),
  in the variant of `docs/aks-primality.md`. With `s = size n`:

  1. reject perfect powers `m^b = n`, `2 ≤ b ≤ s`;
  2. take `r ∈ [2, s^5 + 7]` with `n^i mod r ≠ 1` for `1 ≤ i ≤ s²` (`OrdOK n r`; one exists,
     `exists_ordOK`, from `lcm(1..R) ≥ 2^R`, `Chebyshev.two_pow_le_lcmUpto`);
  3. reject a divisor `a ∈ [2, r]`, `a < n`;
  4. check `(X + a)^n ≡ X^n + a (mod X^r − 1, n)` for `1 ≤ a ≤ r` (`PolyId`).

  `aks_correct`: given `AKSCore`, the main theorem of AKS (2004, Section 4) — stated here, proved
  in `AKSCore.lean` — `n ≥ 2` is prime iff it passes 1, 3 and 4, for any `r ≥ 2` with
  `OrdOK n r`.
-/

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Size

@[expose] public section

namespace Uniform

open Polynomial

/-- The search bound for `r`. -/
def aksR (n : ℕ) : ℕ := n.size ^ 5 + 7

/-- `r` has `n^i mod r ≠ 1` for `1 ≤ i ≤ size(n)²`: if `gcd(r, n) = 1`, then
    `ord_r(n) > size(n)² > log₂² n`. -/
def OrdOK (n r : ℕ) : Prop := ∀ i, 1 ≤ i → i ≤ n.size ^ 2 → n ^ i % r ≠ 1

/-- The AKS identity `(X + a)^n ≡ X^n + a (mod X^r − 1, n)`. -/
def PolyId (n r a : ℕ) : Prop :=
  (X ^ r - 1 : (ZMod n)[X]) ∣ (X + C (a : ZMod n)) ^ n - (X ^ n + C (a : ZMod n))

/-- `n` is a perfect power `m^b` with `2 ≤ b ≤ size n`. -/
def PerfPow (n : ℕ) : Prop := ∃ b m, 2 ≤ b ∧ b ≤ n.size ∧ m ^ b = n

/-- `n` has a divisor `a` with `2 ≤ a ≤ r` and `a < n`. -/
def SmallDiv (n r : ℕ) : Prop := ∃ a, 2 ≤ a ∧ a ≤ r ∧ a < n ∧ a ∣ n

/-- The main theorem of Agrawal, Kayal, Saxena (2004), Section 4 (Lemmas 4.3–4.9, the part of
    Theorem 4.1 showing that `n` is a power of a prime), in the form used here: if every prime
    factor of `n` exceeds `r`, `ord_r(n) > size(n)²`, and the identities hold for `1 ≤ a ≤ r`,
    then `n` is a prime power. It follows from AKS: `size n > log₂ n`, and their
    `ℓ = ⌊√φ(r) log₂ n⌋` is `< φ(r) ≤ r < p` since `φ(r) ≥ ord_r(n) > log₂² n`. Proved as
    `aksCore` (`AKSCore.lean`); see `docs/aks-primality.md`. -/
structure AKSCore : Prop where
  prime_pow : ∀ n r : ℕ, 2 ≤ n → 2 ≤ r → OrdOK n r → (∀ q, q.Prime → q ∣ n → r < q) →
    (∀ a, 1 ≤ a → a ≤ r → PolyId n r a) → ∃ p k, p.Prime ∧ n = p ^ k

/-! **A suitable `r` exists** -/

theorem dvd_of_not_ordOK {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) (h : ¬OrdOK n r) :
    r ∣ ∏ i ∈ Finset.Icc 1 (n.size ^ 2), (n ^ i - 1) := by
  simp only [OrdOK, not_forall, not_not] at h
  obtain ⟨i, h1, h2, h3⟩ := h
  have hi : 1 ≤ n ^ i := Nat.one_le_pow _ _ (by omega)
  have hm : 1 ≡ n ^ i [MOD r] := by
    show 1 % r = n ^ i % r
    rw [h3, Nat.mod_eq_of_lt (by omega)]
  exact dvd_trans ((Nat.modEq_iff_dvd' hi).mp hm)
    (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨h1, h2⟩))

/-- Some `r ∈ [2, size(n)^5 + 7]` has `OrdOK n r`: otherwise `lcm(1..R)` divides
    `∏_{i ≤ s²} (n^i − 1) < 2^{s^5}`, against `lcm(1..R) ≥ 2^R` (AKS 2004, Lemma 4.3, with
    Nair's bound as in `Chebyshev.two_pow_le_lcmUpto`). -/
theorem exists_ordOK {n : ℕ} (hn : 2 ≤ n) : ∃ r, 2 ≤ r ∧ r ≤ aksR n ∧ OrdOK n r := by
  by_contra hne
  push Not at hne
  set L := n.size ^ 2
  set Pr := ∏ i ∈ Finset.Icc 1 L, (n ^ i - 1)
  have hpos : 0 < Pr := Finset.prod_pos fun i hi ↦ by
    have : 2 ≤ n ^ i := le_trans hn (Nat.le_self_pow (by have := (Finset.mem_Icc.mp hi).1; omega) n)
    omega
  have hdvd : Nat.lcmUpto (aksR n) ∣ Pr := by
    apply Finset.lcm_dvd
    intro r hr
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
    rcases Nat.lt_or_ge r 2 with h | h
    · simp [show r = 1 by omega]
    · exact dvd_of_not_ordOK hn h (hne r h h2)
  have h1 : 2 ^ aksR n ≤ Pr :=
    le_trans (Chebyshev.two_pow_le_lcmUpto (by unfold aksR; omega)) (Nat.le_of_dvd hpos hdvd)
  have h2 : Pr ≤ (n ^ L) ^ L := by
    have := Finset.prod_le_pow_card (Finset.Icc 1 L) (fun i ↦ n ^ i - 1) (n ^ L) fun i hi ↦
      le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) (Finset.mem_Icc.mp hi).2)
    simpa using this
  have hL : 0 < L := by have := Nat.size_pos.mpr (show 0 < n by omega); positivity
  have h3 : (n ^ L) ^ L < 2 ^ aksR n := by
    rw [← pow_mul]
    calc n ^ (L * L) < (2 ^ n.size) ^ (L * L) :=
          Nat.pow_lt_pow_left (Nat.lt_size_self n) (by positivity)
      _ = 2 ^ (n.size ^ 5) := by rw [← pow_mul]; congr 1; simp only [L]; ring
      _ ≤ 2 ^ aksR n := Nat.pow_le_pow_right (by norm_num) (by unfold aksR; omega)
  omega

/-! **Correctness from the main theorem** -/

/-- For a prime the identities hold: `(X + a)^p = X^p + a^p = X^p + a` in `(ZMod p)[X]`. -/
theorem polyId_of_prime {p : ℕ} (hp : p.Prime) (r a : ℕ) : PolyId p r a := by
  have : Fact p.Prime := ⟨hp⟩
  unfold PolyId
  rw [add_pow_char, ← C_pow, ZMod.pow_card, sub_self]
  exact dvd_zero _

theorem not_perfPow_of_prime {p : ℕ} (hp : p.Prime) : ¬PerfPow p := by
  rintro ⟨b, m, hb, -, h⟩
  have := (hp.pow_eq_iff.mp h).2; omega

theorem not_smallDiv_of_prime {p : ℕ} (hp : p.Prime) (r : ℕ) : ¬SmallDiv p r := by
  rintro ⟨a, h2, -, hlt, hd⟩
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

/-- A prime power `p^k` with `k ≥ 2` is a `PerfPow`. -/
theorem perfPow_of_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) : PerfPow (p ^ k) := by
  refine ⟨k, p, hk, ?_, rfl⟩
  have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
  have h2 := Nat.lt_size_self (p ^ k)
  have h3 : 2 ^ k < 2 ^ (p ^ k).size := lt_of_le_of_lt h1 h2
  exact ((Nat.pow_lt_pow_iff_right (by norm_num)).mp h3).le

/-- Correctness of the test, given the main theorem: for `n ≥ 2` and any `r ≥ 2` with
    `OrdOK n r`, `n` is prime iff it is no perfect power, has no divisor in `[2, r]` below `n`,
    and satisfies the identities for `1 ≤ a ≤ r`. -/
theorem aks_correct (core : AKSCore) {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) (ho : OrdOK n r) :
    n.Prime ↔ ¬PerfPow n ∧ ¬SmallDiv n r ∧ ∀ a, 1 ≤ a → a ≤ r → PolyId n r a := by
  constructor
  · intro hp
    exact ⟨not_perfPow_of_prime hp, not_smallDiv_of_prime hp r,
      fun a _ _ ↦ polyId_of_prime hp r a⟩
  · rintro ⟨hpp, hsd, hid⟩
    by_contra hnp
    have hmin : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).mp hnp
    have hbig : ∀ q, q.Prime → q ∣ n → r < q := by
      intro q hq hqn
      by_contra hle
      have hm := Nat.minFac_le_of_dvd hq.two_le hqn
      have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
      exact hsd ⟨n.minFac, hmp.two_le, by omega, hmin, Nat.minFac_dvd n⟩
    obtain ⟨p, k, hp, rfl⟩ := core.prime_pow _ r hn hr ho hbig hid
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · simp at hn
      · exact hnp (by simpa using hp)
    · exact hpp (perfPow_of_pow hp hk)

end Uniform

end
