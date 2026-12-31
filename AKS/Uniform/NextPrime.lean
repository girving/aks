module
/-
  # Next-Prime Programs: the Hypotheses

  The block separators use the prime `PrimeGap.nextPrime n hn` (`AKS/PrimeGap/GapGRH.lean`):
  the least prime `p ≡ 5 (mod 8)` with `n < p` and `64 p ≤ 65 n`. Computing it at polylog cost
  needs two inputs we do not formalize, kept apart:

  - `PrimalityProg`: a primality test at polylog cost. The uniformity results assume this whole
    structure. It is true (Agrawal, Kayal, Saxena, *PRIMES is in P* (2004)): `aksPrimality`
    (`AKSTop.lean`) builds one from `AKSCore`, the paper's main theorem (Section 4), which is
    not formalized.
  - `SmallGaps C e`: a gap bound, purely number-theoretic: above every `n ≥ 7362` there is a
    prime `≡ 5 (mod 8)` within `C b^e`, `b` the bit length of `n`. `CramerFiveMod8` is
    `SmallGaps 4 2`: Cramér's conjecture for the class `5 mod 8`. Unproved (GRH gives gaps of
    order `√n log n` only).

  From both, `PrimalityProg.nextPrimeProg` (`NextPrimeCost.lean`) builds a `NextPrimeProg`:
  scan `n + 1, n + 2, …` (`NextPrimeScan.lean`).

  The statements do not import `GapGRH` (which pulls in GRH): the prime is `Nat.find h` for any
  existence proof `h`, and `PrimeGap.nextPrime n hn` is by definition
  `Nat.find (PrimeGap.exists_prime_five_mod_eight_nat hn)`, so `P.eval_eq n hn _` closes
  `P.prog.eval [n] = PrimeGap.nextPrime n hn`, and `SmallGaps.find_sub_le` gives
  `PrimeGap.nextPrime n hn - n ≤ C b^e`.
-/

public import AKS.Uniform.Prog
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Uniform

/-- A primality test: on input `[m]`, register `0` is `1` if `m` is prime and `0` otherwise, at
    cost at most `c (b + 1)^d` for `b` the bit length of `m`. -/
structure PrimalityProg where
  prog : Prog
  c : ℕ
  d : ℕ
  eval_eq : ∀ m, prog.eval [m] = if m.Prime then 1 else 0
  cost_le : ∀ m, prog.cost [m] ≤ c * (m.size + 1) ^ d

/-- Gaps for primes `≡ 5 (mod 8)`: above every `n ≥ 7362` there is one within `C b^e`, `b` the
    bit length of `n`. Equivalent to `PrimeGap.nextPrime n hn - n ≤ C b^e`
    (see `SmallGaps.find_sub_le`). -/
def SmallGaps (C e : ℕ) : Prop :=
  ∀ n, 7362 ≤ n → ∃ p, p.Prime ∧ p % 8 = 5 ∧ n < p ∧ p ≤ n + C * n.size ^ e

/-- Cramér's conjecture for primes `≡ 5 (mod 8)`: the next one above `n ≥ 7362` is within
    `4 b²`, `b` the bit length of `n`. Cramér's model predicts gaps up to about `φ(8) ln² n =
    4 ln² n` in one class mod `8` (Granville's refinement: about `4.49 ln² n`), and
    `4 b² ≥ 4 log₂² n ≈ 8.3 ln² n`. Checked to `10^12` by `rust/prime-gaps-5mod8.rs`: the
    largest ratio of the gap to `b²` is `1.436` (`n = 373256076437`, gap `2184`), `3.08 ln² n`. -/
def CramerFiveMod8 : Prop := SmallGaps 4 2

/-- `q` is the least prime `≡ 5 (mod 8)` above `n`. -/
def IsNextPrime (n q : ℕ) : Prop :=
  q.Prime ∧ q % 8 = 5 ∧ n < q ∧ ∀ m, n < m → m < q → ¬(m.Prime ∧ m % 8 = 5)

/-- The least prime `≡ 5 (mod 8)` above `n` is the least one that is also at most `65 n / 64`,
    whenever the latter exists. -/
theorem IsNextPrime.eq_find {n q : ℕ} (hq : IsNextPrime n q)
    (h : ∃ p, p.Prime ∧ p % 8 = 5 ∧ n < p ∧ 64 * p ≤ 65 * n) : q = Nat.find h := by
  obtain ⟨hp, h8, hn, h64⟩ := Nat.find_spec h
  have hle : q ≤ Nat.find h := by
    by_contra hlt
    exact hq.2.2.2 _ hn (by omega) ⟨hp, h8⟩
  exact le_antisymm hle (Nat.find_min' h ⟨hq.1, hq.2.1, hq.2.2.1, by omega⟩)

/-- `SmallGaps` bounds the gap to `PrimeGap.nextPrime`: take `h` to be
    `PrimeGap.exists_prime_five_mod_eight_nat hn`. -/
theorem SmallGaps.find_sub_le {C e n : ℕ} (hg : SmallGaps C e) (hn : 7362 ≤ n)
    (h : ∃ p, p.Prime ∧ p % 8 = 5 ∧ n < p ∧ 64 * p ≤ 65 * n) :
    Nat.find h - n ≤ C * n.size ^ e := by
  obtain ⟨p, hp, h8, hnp, hpG⟩ := hg n hn
  have h64 := (Nat.find_spec h).2.2.2
  have : Nat.find h ≤ p := by
    rcases le_or_gt (Nat.find h) p with hle | hlt
    · exact hle
    · exact Nat.find_min' h ⟨hp, h8, hnp, by omega⟩
  omega

/-- A program for the least prime `p ≡ 5 (mod 8)` with `n < p` and `64 p ≤ 65 n`: on input `[n]`
    it writes the prime to register `0`, at cost at most `c (b + 1)^d` for `b` the bit length of
    `n`. Correctness is asked from `7362` on, where `PrimeGap.nextPrime` is defined; the cost bound
    for every `n`, so callers need not track the range. -/
structure NextPrimeProg where
  prog : Prog
  c : ℕ
  d : ℕ
  eval_eq : ∀ n, 7362 ≤ n → ∀ h : ∃ p, p.Prime ∧ p % 8 = 5 ∧ n < p ∧ 64 * p ≤ 65 * n,
    prog.eval [n] = Nat.find h
  cost_le : ∀ n, prog.cost [n] ≤ c * (n.size + 1) ^ d

namespace NextPrimeProg

variable (P : NextPrimeProg) {n : ℕ}

theorem eval_spec (hn : 7362 ≤ n) (h : ∃ p, p.Prime ∧ p % 8 = 5 ∧ n < p ∧ 64 * p ≤ 65 * n) :
    (P.prog.eval [n]).Prime ∧ P.prog.eval [n] % 8 = 5 ∧ n < P.prog.eval [n] ∧
      64 * P.prog.eval [n] ≤ 65 * n := by
  rw [P.eval_eq n hn h]; exact Nat.find_spec h

theorem eval_lt (hn : 7362 ≤ n) (h : ∃ p, p.Prime ∧ p % 8 = 5 ∧ n < p ∧ 64 * p ≤ 65 * n) :
    P.prog.eval [n] < 2 * n := by
  have := (P.eval_spec hn h).2.2.2; omega

/-- The prime has at most one bit more than `n`. -/
theorem size_eval_le (hn : 7362 ≤ n) (h : ∃ p, p.Prime ∧ p % 8 = 5 ∧ n < p ∧ 64 * p ≤ 65 * n) :
    (P.prog.eval [n]).size ≤ n.size + 1 := by
  have h1 := P.eval_lt hn h
  have h2 := Nat.lt_size_self n
  rw [Nat.size_le, Nat.pow_succ]; omega

/-- The cost bound in the `CostLe` form of `Family`. -/
theorem costLe : CostLe P.prog (fun xs ↦ ∃ n, xs = [n]) P.c P.d := by
  rintro _ ⟨n, rfl⟩
  have : maxIn [n] = n := by simp [maxIn]
  rw [this]; exact P.cost_le n

end NextPrimeProg

end Uniform

end
