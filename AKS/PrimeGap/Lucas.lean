module
/-
  # Chained Lucas Certificates for Primes `5 mod 8`

  A certificate `(q, s, j, a)` names `q = 4 s P + 1`, where `s` is odd with all prime factors below
  `100` and `P` is a prime proved earlier in the chain (or `1`), so Lucas's test
  (`Mathlib.Tactic.Primality.Lucas`) with root `a` needs only primes already proved: a Pratt
  certificate whose tree is the chain itself. The base is the primes in `(97, 2^14)`, by trial
  division (`tdPrime`). Primes `5 mod 8` have `q - 1 = 4 · odd`, too few powers of `2` for Proth's test.

  Key result:
  - `walk_sound`: the primes of a valid certificate list are prime and `5 mod 8`
-/

public import Mathlib.Data.Nat.Sqrt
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

/-- Trial division by `2, …, 127` (those with `m² ≤ p`), which proves primality below `2^14`. -/
def tdPrime (p : ℕ) : Bool :=
  (2 ≤ p && p < 2 ^ 14) && (List.range' 2 126).all fun m ↦ p < m * m || p % m != 0

theorem tdPrime_prime {p : ℕ} (h : tdPrime p = true) : p.Prime := by
  simp only [tdPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, h14⟩, hall⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm hms hdvd ↦ ?_⟩
  have hs : Nat.sqrt p < 128 := Nat.sqrt_lt'.mpr (by omega)
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  rcases hall m ⟨hm, by omega⟩ with hlt | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

/-- The large factor of a certificate `(q, s, j, a)` against the primes `L` proved so far (newest
first): `1` for `j = 0`, else the prime `j - 1` places back. -/
def certP (L : List ℕ) (c : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if c.2.2.1 = 0 then 1 else L.getD (c.2.2.1 - 1) 0

/-- The factorization of `q - 1 = 4 s P` claimed by the certificate. -/
def certFac (L : List ℕ) (c : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  (2, 2) :: smoothFac c.2.1 ++ if c.2.2.1 = 0 then [] else [(certP L c, 1)]

/-- A certificate `(q, s, j, a)` is valid if `q = 4 s P + 1` is `5 mod 8`, its large factor `P`
was proved, and Lucas's test passes with root `a`. The prime `q` is given explicitly, so the
kernel never re-evaluates the chain. -/
def certOK (L : List ℕ) (c : ℕ × ℕ × ℕ × ℕ) : Bool :=
  c.1 == 4 * c.2.1 * certP L c + 1 && c.1 % 8 == 5 && (c.2.2.1 == 0 || 97 < certP L c) &&
    Mathlib.Tactic.Primality.lucasCheck c.1 c.2.2.2 (certFac L c)

/-- Check certificates in order, each against the primes proved before it. -/
def walk : List ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | L, c :: cs => certOK L c && walk (c.1 :: L) cs

/-- The primes proved before the given certificate files (newest file first), newest first, on
top of `base`. -/
def before (base : List ℕ) : List (List (ℕ × ℕ × ℕ × ℕ)) → List ℕ
  | [] => base
  | c :: cs => (c.map Prod.fst).reverse ++ before base cs

/-- Checking a list of certificates in two parts. -/
theorem walk_append (L : List ℕ) (a b : List (ℕ × ℕ × ℕ × ℕ)) :
    walk L (a ++ b) = (walk L a && walk ((a.map Prod.fst).reverse ++ L) b) := by
  induction a generalizing L with
  | nil => simp [walk]
  | cons c a ih => simp [walk, ih, Bool.and_assoc]

theorem getD_mem {L : List ℕ} {i : ℕ} (h : L.getD i 0 ≠ 0) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem?_getD] at h ⊢
  cases hx : L[i]? with
  | none => rw [hx] at h; exact absurd rfl h
  | some x => exact List.mem_of_getElem? hx

theorem certOK_prime {L : List ℕ} (hL : ∀ x ∈ L, x.Prime) {c : ℕ × ℕ × ℕ × ℕ}
    (h : certOK L c = true) : c.1.Prime ∧ c.1 % 8 = 5 := by
  simp only [certOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, h8⟩, hP⟩, hl⟩ := h
  refine ⟨Mathlib.Tactic.Primality.prime_of_lucasCheck (fun f hf ↦ ?_) hl, h8⟩
  simp only [certFac, List.cons_append, List.mem_cons, List.mem_append] at hf
  rcases hf with rfl | hf | hf
  · exact Nat.prime_two
  · exact smoothFac_prime _ f hf
  · by_cases hj : c.2.2.1 = 0
    · simp [hj] at hf
    · simp only [hj, ↓reduceIte, List.mem_singleton] at hf
      subst hf
      have hP' : 97 < certP L c := hP.resolve_left hj
      simp only [certP, hj, ↓reduceIte] at hP' ⊢
      exact hL _ (getD_mem (by omega))

/-- Every prime of a valid certificate list is prime and `5 mod 8`. -/
theorem walk_sound : ∀ (cs : List (ℕ × ℕ × ℕ × ℕ)) (L : List ℕ), (∀ x ∈ L, x.Prime) →
    walk L cs = true → ∀ c ∈ cs, c.1.Prime ∧ c.1 % 8 = 5
  | [], _, _, _, c, hc => by simp at hc
  | c :: cs, L, hL, h, d, hd => by
    simp only [walk, Bool.and_eq_true] at h
    have hc := certOK_prime hL h.1
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact walk_sound cs _ (fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc.1
        · exact hL x hx) h.2 d hd

end PrimeGap

end
