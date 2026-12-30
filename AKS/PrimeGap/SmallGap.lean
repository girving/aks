module
/-
  # Primes `1 mod 4` with Short Gaps, from `2483` to `2^96`

  Below `2^14`: 141 primes, proved prime by trial division. From `2^14`: a chain of 3905 primes `p ≡ 1 (mod 4)`, each at most `65/64` times the one before, from
  `16381` to past `2^96`. Each has a Lucas certificate (`AKS/PrimeGap/Lucas.lean`); the data is in
  `AKS/PrimeGap/Certs/`, found by a greedy search (each step the largest valid prime).

  Key result:
  - `exists_prime_one_mod_four_small`: for `2483 ≤ n < 2^96` there is a prime `p ≡ 1 (mod 4)` with
    `n < p` and `64 p ≤ 65 n`
-/

public import Mathlib.Data.Nat.Sqrt
public import AKS.PrimeGap.Certs.C0
public import AKS.PrimeGap.Certs.C1
public import AKS.PrimeGap.Certs.C2
public import AKS.PrimeGap.Certs.C3
public import AKS.PrimeGap.Certs.C4
public import AKS.PrimeGap.Certs.C5
public import AKS.PrimeGap.Certs.C6
public import AKS.PrimeGap.Certs.C7

@[expose] public section

namespace PrimeGap

/-- `(k, m, a)`: the prime `k * 2 ^ m + 1`, with primitive root `a`. 3905 entries. -/
def certs : List (ℕ × ℕ × ℕ) := certs0 ++ certs1 ++ certs2 ++ certs3 ++ certs4 ++ certs5 ++ certs6 ++ certs7

theorem certs_ok : certs.all certOK = true := by
  simp only [certs, List.all_append, certs0_ok, certs1_ok, certs2_ok, certs3_ok, certs4_ok, certs5_ok, certs6_ok, certs7_ok, Bool.and_self]

/-- Primes `1 mod 4` from `2521` to `16301`, each at most `65/64` times the one before. -/
def smallChain : List ℕ := [
  2521, 2557, 2593, 2633, 2657, 2693, 2729, 2753, 2789, 2801, 2837, 2861,
  2897, 2917, 2957, 3001, 3041, 3061, 3089, 3137, 3181, 3229, 3257, 3301,
  3329, 3373, 3413, 3461, 3469, 3517, 3557, 3593, 3637, 3677, 3733, 3769,
  3821, 3877, 3929, 3989, 4049, 4093, 4153, 4217, 4273, 4337, 4397, 4457,
  4517, 4561, 4621, 4673, 4733, 4801, 4861, 4933, 5009, 5081, 5153, 5233,
  5309, 5381, 5449, 5521, 5581, 5657, 5741, 5821, 5897, 5981, 6073, 6133,
  6221, 6317, 6397, 6481, 6581, 6673, 6761, 6857, 6961, 7069, 7177, 7253,
  7349, 7457, 7573, 7681, 7793, 7901, 8017, 8117, 8237, 8353, 8461, 8581,
  8713, 8849, 8969, 9109, 9241, 9377, 9521, 9661, 9781, 9929, 10069, 10193,
  10337, 10477, 10613, 10753, 10909, 11069, 11213, 11369, 11497, 11657, 11833, 11981,
  12161, 12329, 12517, 12697, 12893, 13093, 13297, 13477, 13681, 13877, 14081, 14293,
  14489, 14713, 14929, 15161, 15377, 15601, 15817, 16061, 16301]

/-- Trial division by `2, …, 127` (those with `m² ≤ p`), which proves primality below `2^14`. -/
def tdOK (p : ℕ) : Bool :=
  (2 ≤ p && p < 2 ^ 14 && p % 4 == 1) && (List.range' 2 126).all fun m ↦ p < m * m || p % m != 0

theorem tdOK_prime {p : ℕ} (h : tdOK p = true) : p.Prime ∧ p % 4 = 1 := by
  simp only [tdOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range'_1, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h2, h14⟩, h4⟩, hall⟩ := h
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm hms hdvd ↦ ?_⟩, h4⟩
  have hs : Nat.sqrt p < 128 := Nat.sqrt_lt'.mpr (by omega)
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  rcases hall m ⟨hm, by omega⟩ with hlt | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

theorem smallChain_ok : smallChain.all tdOK = true := by decide +kernel

/-- Increasing, with each step at most `num / den`. -/
def chainOK (num den : ℕ) : List ℕ → Bool
  | a :: b :: r => (a < b && den * b ≤ num * a) && chainOK num den (b :: r)
  | _ => true

/-- The whole chain. Its head `2483` need not be prime: it only bounds `n` from below. -/
def chain : List ℕ := 2483 :: (smallChain ++ certs.map certPrime)

theorem chain_ok : chainOK 65 64 chain = true := by decide +kernel

theorem last_ge : 2 ^ 96 ≤ chain.getLast (List.cons_ne_nil _ _) := by decide +kernel

/-- In a `num / den`-chain from `a`, every `n` from `a` to below the end has a member of the chain
in `(n, num n / den]`. -/
theorem chain_cover {num den : ℕ} : ∀ (L : List ℕ) (a : ℕ), chainOK num den (a :: L) = true →
    ∀ n, a ≤ n → n < (a :: L).getLast (List.cons_ne_nil _ _) →
      ∃ p ∈ L, n < p ∧ den * p ≤ num * n
  | [], a, _, n, han, hn => absurd hn (by simpa using han)
  | b :: L, a, hc, n, han, hn => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨-, hab⟩, hc⟩ := hc
    by_cases hb : n < b
    · exact ⟨b, List.mem_cons_self, hb, hab.trans (Nat.mul_le_mul_left num han)⟩
    · rw [List.getLast_cons_cons] at hn
      obtain ⟨p, hp, h⟩ := chain_cover L b hc n (by omega) hn
      exact ⟨p, List.mem_cons_of_mem b hp, h⟩

theorem mem_chain_prime {p : ℕ} (hp : p ∈ smallChain ++ certs.map certPrime) :
    p.Prime ∧ p % 4 = 1 := by
  rcases List.mem_append.mp hp with hp | hp
  · exact tdOK_prime (List.all_eq_true.mp smallChain_ok p hp)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    have h := List.all_eq_true.mp certs_ok c hc
    exact ⟨certPrime_prime h, certPrime_mod_four h⟩

/-- Primes `1 mod 4` have relative gaps at most `1/64` from `2483` to `2^96`. -/
theorem exists_prime_one_mod_four_small {n : ℕ} (h1 : 2483 ≤ n) (h2 : n < 2 ^ 96) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < p ∧ 64 * p ≤ 65 * n := by
  obtain ⟨p, hp, h⟩ := chain_cover _ 2483 chain_ok n h1 (lt_of_lt_of_le h2 last_ge)
  exact ⟨p, (mem_chain_prime hp).1, (mem_chain_prime hp).2, h⟩

end PrimeGap

end
