module
/-
  # Short Gaps Between Primes `1 mod 4`

  Combines the certificates below `2^96` (`SmallGap.lean`) with GRH above it (`Gap.lean`, GRH
  supplied by `AKS/Deps/GRH.lean`).

  Key results:
  - `exists_prime_one_mod_four_nat`: for every `n ≥ 2483` there is a prime `p ≡ 1 (mod 4)` with
    `n < p` and `64 p ≤ 65 n`
  - `nextPrime`: the least such prime, computable
-/

public import AKS.PrimeGap.Gap
public import AKS.PrimeGap.SmallGap
public import AKS.Deps.GRH

@[expose] public section

namespace PrimeGap

theorem dirichletLNonvanishingRightOfHalf : DirichletLNonvanishingRightOfHalf :=
  fun _ _ χ _ hs h ↦ GRH.LFunction_ne_zero χ hs h

theorem exists_prime_one_mod_four_of_large {x : ℝ} (hx : 2 ^ 96 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ x < p ∧ (p : ℝ) ≤ (1 + 1 / 64) * x :=
  exists_prime_one_mod_four dirichletLNonvanishingRightOfHalf hx

/-- Primes `1 mod 4` have relative gaps at most `1/64` from `2483` on. -/
theorem exists_prime_one_mod_four_nat {n : ℕ} (hn : 2483 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < p ∧ 64 * p ≤ 65 * n := by
  by_cases h : n < 2 ^ 96
  · exact exists_prime_one_mod_four_small hn h
  · have hx : (2 : ℝ) ^ 96 ≤ n := by exact_mod_cast not_lt.mp h
    obtain ⟨p, hp, h4, hnp, hpn⟩ := exists_prime_one_mod_four_of_large hx
    refine ⟨p, hp, h4, by exact_mod_cast hnp, ?_⟩
    have : (64 * p : ℝ) ≤ 65 * n := by linarith
    exact_mod_cast this

/-- The least prime `p ≡ 1 (mod 4)` with `n < p` and `64 p ≤ 65 n`. -/
def nextPrime (n : ℕ) (hn : 2483 ≤ n) : ℕ :=
  Nat.find (exists_prime_one_mod_four_nat hn)

theorem nextPrime_spec (n : ℕ) (hn : 2483 ≤ n) :
    (nextPrime n hn).Prime ∧ nextPrime n hn % 4 = 1 ∧ n < nextPrime n hn ∧
      64 * nextPrime n hn ≤ 65 * n :=
  Nat.find_spec (exists_prime_one_mod_four_nat hn)

end PrimeGap

end
