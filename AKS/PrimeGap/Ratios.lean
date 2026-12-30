module
/-
  # Weaker Gap Ratios, Down to Their Least Thresholds

  For each ratio `r` below, every `n` from the threshold on has a prime `p ≡ 1 (mod 4)` with
  `n < p ≤ r n`, and the threshold is the least that works.

  | ratio | from |
  | `33/32` | `1805` |
  | `17/16` | `480` |
  | `9/8` | `204` |
  | `5/4` | `43` |
  | `3/2` | `20` |
  | `2` | `7` |

  From `2483` on each follows from the `65/64` result (`exists_prime_one_mod_four_nat`); below it a
  short chain of primes proved by trial division covers the rest.
-/

public import AKS.PrimeGap.GapGRH

@[expose] public section

namespace PrimeGap

/-- A `num / den`-chain from `a` up to `2483`, of primes proved by trial division, gives the
`num / den` gap from `a` on. -/
theorem exists_of_chain {num den a : ℕ} {L : List ℕ} (hr : 65 * den ≤ 64 * num)
    (hc : chainOK num den (a :: L) = true) (hp : L.all tdOK = true)
    (hl : 2483 ≤ (a :: L).getLast (List.cons_ne_nil _ _)) {n : ℕ} (hn : a ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < p ∧ den * p ≤ num * n := by
  by_cases h : n < 2483
  · obtain ⟨p, hpL, h⟩ := chain_cover L a hc n hn (by omega)
    obtain ⟨hpr, h4⟩ := tdOK_prime (List.all_eq_true.mp hp p hpL)
    exact ⟨p, hpr, h4, h⟩
  · obtain ⟨p, hpr, h4, hnp, hpn⟩ := exists_prime_one_mod_four_nat (n := n) (by omega)
    refine ⟨p, hpr, h4, hnp, Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 64)⟩
    calc 64 * (den * p) = den * (64 * p) := by ring
      _ ≤ den * (65 * n) := Nat.mul_le_mul_left den hpn
      _ = (65 * den) * n := by ring
      _ ≤ (64 * num) * n := Nat.mul_le_mul_right n hr
      _ = 64 * (num * n) := by ring

/-- Primes `1 mod 4` from `1861` to `2549`, each at most `33/32` times the one before. -/
def chain_33_32 : List ℕ := [1861, 1913, 1949, 1997, 2053, 2113, 2161, 2221, 2281, 2341, 2393, 2441, 2477, 2549]

/-- Primes `1 mod 4` have relative gaps at most `33/32 - 1` from `1805` on. -/
theorem exists_prime_one_mod_four_33_32 {n : ℕ} (hn : 1805 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < p ∧ 32 * p ≤ 33 * n :=
  exists_of_chain (a := 1805) (L := chain_33_32) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hn

/-- Primes `1 mod 4` from `509` to `2557`, each at most `17/16` times the one before. -/
def chain_17_16 : List ℕ := [509, 521, 541, 569, 601, 617, 653, 677, 709, 733, 773, 821, 857, 881, 929, 977, 1033, 1097, 1153, 1217, 1289, 1361, 1433, 1493, 1553, 1637, 1733, 1801, 1913, 2029, 2153, 2281, 2417, 2557]

/-- Primes `1 mod 4` have relative gaps at most `17/16 - 1` from `480` on. -/
theorem exists_prime_one_mod_four_17_16 {n : ℕ} (hn : 480 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < p ∧ 16 * p ≤ 17 * n :=
  exists_of_chain (a := 480) (L := chain_17_16) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hn

/-- Primes `1 mod 4` from `229` to `2633`, each at most `9/8` times the one before. -/
def chain_9_8 : List ℕ := [229, 257, 281, 313, 349, 389, 433, 461, 509, 569, 617, 677, 761, 853, 953, 1069, 1201, 1321, 1481, 1657, 1861, 2089, 2341, 2633]

/-- Primes `1 mod 4` have relative gaps at most `9/8 - 1` from `204` on. -/
theorem exists_prime_one_mod_four_9_8 {n : ℕ} (hn : 204 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < p ∧ 8 * p ≤ 9 * n :=
  exists_of_chain (a := 204) (L := chain_9_8) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hn

/-- Primes `1 mod 4` from `53` to `3089`, each at most `5/4` times the one before. -/
def chain_5_4 : List ℕ := [53, 61, 73, 89, 109, 113, 137, 157, 193, 241, 293, 353, 433, 541, 673, 829, 1033, 1289, 1609, 1997, 2477, 3089]

/-- Primes `1 mod 4` have relative gaps at most `5/4 - 1` from `43` on. -/
theorem exists_prime_one_mod_four_5_4 {n : ℕ} (hn : 43 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < p ∧ 4 * p ≤ 5 * n :=
  exists_of_chain (a := 43) (L := chain_5_4) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hn

/-- Primes `1 mod 4` from `29` to `2557`, each at most `3/2` times the one before. -/
def chain_3_2 : List ℕ := [29, 41, 61, 89, 113, 157, 233, 349, 521, 773, 1153, 1721, 2557]

/-- Primes `1 mod 4` have relative gaps at most `3/2 - 1` from `20` on. -/
theorem exists_prime_one_mod_four_3_2 {n : ℕ} (hn : 20 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < p ∧ 2 * p ≤ 3 * n :=
  exists_of_chain (a := 20) (L := chain_3_2) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hn

/-- Primes `1 mod 4` from `13` to `2969`, each at most `2/1` times the one before. -/
def chain_2_1 : List ℕ := [13, 17, 29, 53, 101, 197, 389, 773, 1493, 2969]

/-- Primes `1 mod 4` have relative gaps at most `2/1 - 1` from `7` on. -/
theorem exists_prime_one_mod_four_2_1 {n : ℕ} (hn : 7 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < p ∧ 1 * p ≤ 2 * n :=
  exists_of_chain (a := 7) (L := chain_2_1) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hn

end PrimeGap

end
