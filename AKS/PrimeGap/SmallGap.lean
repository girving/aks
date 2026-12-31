module
/-
  # Short Prime Gaps Below `2^96`

  Primes `5 mod 8`, ratio `65/64`, from `7362` to `2^96`: below `2^14`, 62 primes by trial
  division; from there a chain of 3699 primes with chained Lucas certificates
  (`AKS/PrimeGap/Lucas.lean`, data in `AKS/PrimeGap/Certs/`, from `rust/prime-chain.rs`: each
  step the largest valid prime). Each data file `Cₖ` is checked by its own module `Kₖ`, in parallel. `7362` is the least threshold for `5 mod 8` and `65/64`.

  Primes `1 mod 4`, ratio `65/64`, from `2483` to `7362`: 141 primes by trial division
  (above `7362` the `5 mod 8` primes serve).

  Key results:
  - `exists_prime_five_mod_eight_small`: for `7362 ≤ n < 2^96` there is a prime `p ≡ 5 (mod 8)`
    with `n < p` and `64 p ≤ 65 n`
  - `exists_prime_one_mod_four_mid`: for `2483 ≤ n < 7362` there is a prime `p ≡ 1 (mod 4)` with
    `n < p` and `64 p ≤ 65 n`
-/

public import AKS.PrimeGap.Certs.K0
public import AKS.PrimeGap.Certs.K1
public import AKS.PrimeGap.Certs.K2
public import AKS.PrimeGap.Certs.K3
public import AKS.PrimeGap.Certs.K4
public import AKS.PrimeGap.Certs.K5
public import AKS.PrimeGap.Certs.K6
public import AKS.PrimeGap.Certs.K7

@[expose] public section

namespace PrimeGap

/-! **Chains** -/

/-- Increasing, with each step at most `num / den`. -/
def chainOK (num den : ℕ) : List ℕ → Bool
  | a :: b :: r => (a < b && den * b ≤ num * a) && chainOK num den (b :: r)
  | _ => true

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

/-! **Primes `5 mod 8`** -/

/-- Trial division for a prime `5 mod 8` below `2^14`. -/
def tdOK8 (p : ℕ) : Bool := tdPrime p && p % 8 == 5

/-- Primes `5 mod 8` from `7477` to `16189`, each at most `65/64` times the one before. -/
def smallChain8 : List ℕ := [
  7477, 7589, 7669, 7757, 7877, 7949, 8069, 8117, 8237, 8317, 8429, 8501,
  8629, 8741, 8861, 8941, 9029, 9157, 9293, 9437, 9533, 9677, 9781, 9901,
  10037, 10181, 10333, 10477, 10613, 10733, 10861, 10973, 11117, 11261, 11317, 11437,
  11597, 11717, 11821, 11981, 12157, 12301, 12437, 12613, 12781, 12973, 13109, 13309,
  13477, 13669, 13877, 14029, 14221, 14437, 14653, 14869, 15101, 15277, 15493, 15733,
  15973, 16189]

theorem basePrimes_ok : basePrimes.all tdPrime = true := by decide +kernel

theorem basePrimes_prime : ∀ p ∈ basePrimes, p.Prime := fun p hp ↦
  tdPrime_prime (List.all_eq_true.mp basePrimes_ok p hp)

/-- 3699 certificates: see `certOK`. -/
def certs : List (ℕ × ℕ × ℕ × ℕ) :=
  certs0 ++ certs1 ++ certs2 ++ certs3 ++ certs4 ++ certs5 ++ certs6 ++ certs7

theorem certs_ok : walk basePrimes certs = true := by
  have h1 := certs1_ok; have h2 := certs2_ok; have h3 := certs3_ok; have h4 := certs4_ok
  have h5 := certs5_ok; have h6 := certs6_ok; have h7 := certs7_ok
  have h0 := certs0_ok
  simp only [before] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [certs, List.append_assoc, walk_append, h0, h1, h2, h3, h4, h5, h6, h7,
    Bool.and_self]

theorem smallChain8_ok : smallChain8.all tdOK8 = true := by decide +kernel

/-- The whole chain. Its head `7362` need not be prime: it only bounds `n` from below. -/
def chain8 : List ℕ := 7362 :: (smallChain8 ++ certs.map Prod.fst)

theorem chain8_ok : chainOK 65 64 chain8 = true := by decide +kernel

theorem chain8_last : 2 ^ 96 ≤ chain8.getLast (List.cons_ne_nil _ _) := by decide +kernel

theorem mem_chain8_prime {p : ℕ} (hp : p ∈ smallChain8 ++ certs.map Prod.fst) :
    p.Prime ∧ p % 8 = 5 := by
  rcases List.mem_append.mp hp with hp | hp
  · have h := List.all_eq_true.mp smallChain8_ok p hp
    simp only [tdOK8, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨tdPrime_prime h.1, h.2⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact walk_sound certs _ basePrimes_prime certs_ok c hc

/-- Primes `5 mod 8` have relative gaps at most `1/64` from `7362` to `2^96`. -/
theorem exists_prime_five_mod_eight_small {n : ℕ} (h1 : 7362 ≤ n) (h2 : n < 2 ^ 96) :
    ∃ p : ℕ, p.Prime ∧ p % 8 = 5 ∧ n < p ∧ 64 * p ≤ 65 * n := by
  obtain ⟨p, hp, h⟩ := chain_cover _ 7362 chain8_ok n h1 (lt_of_lt_of_le h2 chain8_last)
  exact ⟨p, (mem_chain8_prime hp).1, (mem_chain8_prime hp).2, h⟩

/-! **Primes `1 mod 4`** -/

/-- Trial division for a prime `1 mod 4` below `2^14`. -/
def tdOK (p : ℕ) : Bool := tdPrime p && p % 4 == 1

theorem tdOK_prime {p : ℕ} (h : tdOK p = true) : p.Prime ∧ p % 4 = 1 := by
  simp only [tdOK, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨tdPrime_prime h.1, h.2⟩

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

theorem smallChain_ok : smallChain.all tdOK = true := by decide +kernel

theorem chain4_ok : chainOK 65 64 (2483 :: smallChain) = true := by decide +kernel

/-- Primes `1 mod 4` have relative gaps at most `1/64` from `2483` to `7362`. -/
theorem exists_prime_one_mod_four_mid {n : ℕ} (h1 : 2483 ≤ n) (h2 : n < 7362) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < p ∧ 64 * p ≤ 65 * n := by
  obtain ⟨p, hp, h⟩ := chain_cover _ 2483 chain4_ok n h1
    (lt_of_lt_of_le h2 (by decide +kernel))
  exact ⟨p, (tdOK_prime (List.all_eq_true.mp smallChain_ok p hp)).1,
    (tdOK_prime (List.all_eq_true.mp smallChain_ok p hp)).2, h⟩

end PrimeGap

end
