module
/-
  # Lucas Certificates for Primes `k * 2 ^ m + 1`

  A certificate `(k, m, a)` names `p = k * 2 ^ m + 1` with primitive root `a`. When every prime
  factor of `k` is below `100`, Lucas's test (`Mathlib.Tactic.Primality.Lucas`) only needs the
  primes below `100`, so the kernel checks a certificate by evaluating `certOK`.

  Key results:
  - `certPrime_prime`, `certPrime_mod_four`: a valid certificate's prime is prime and `1 mod 4`
-/

public import Mathlib.Tactic.Primality.Lucas

@[expose] public section

namespace PrimeGap

/-- The primes below `100`. -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

theorem smallPrimes_prime : ∀ q ∈ smallPrimes, q.Prime := by decide

/-- The exponent of `q` in `n`, searching at most `fuel` powers. -/
def expo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if 0 < n ∧ n % q = 0 then expo q fuel (n / q) + 1 else 0

/-- The factorization of `n` over `smallPrimes`; `lucasCheck` verifies that it is complete. -/
def smoothFac (n : ℕ) : List (ℕ × ℕ) :=
  (smallPrimes.map fun q ↦ (q, expo q 128 n)).filter fun f ↦ f.2 != 0

theorem smoothFac_prime (n : ℕ) : ∀ f ∈ smoothFac n, f.1.Prime := by
  intro f hf
  obtain ⟨hf, -⟩ := List.mem_filter.mp hf
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
  exact smallPrimes_prime q hq

/-- The prime of a certificate `(k, m, a)`. -/
def certPrime (c : ℕ × ℕ × ℕ) : ℕ := c.1 * 2 ^ c.2.1 + 1

/-- A certificate is valid if Lucas's test passes with root `a`, and its prime is `1 mod 4`. -/
def certOK (c : ℕ × ℕ × ℕ) : Bool :=
  certPrime c % 4 == 1 && Mathlib.Tactic.Primality.lucasCheck (certPrime c) c.2.2
    (smoothFac (certPrime c - 1))

theorem certPrime_prime {c : ℕ × ℕ × ℕ} (h : certOK c = true) : (certPrime c).Prime := by
  simp only [certOK, Bool.and_eq_true] at h
  exact Mathlib.Tactic.Primality.prime_of_lucasCheck (smoothFac_prime _) h.2

theorem certPrime_mod_four {c : ℕ × ℕ × ℕ} (h : certOK c = true) : certPrime c % 4 = 1 := by
  simp only [certOK, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

end PrimeGap

end
