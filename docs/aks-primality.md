# AKS primality as a uniform program

Goal: discharge `Uniform.PrimalityProg` (`AKS/Uniform/NextPrime.lean`) with the test of Agrawal,
Kayal and Saxena, *PRIMES is in P*, Annals of Mathematics 160 (2004), 781–793.

## Prior formalizations

- Hing-Lun Chan and Michael Norrish, HOL4: *Mechanisation of AKS Algorithm: Part 1 — the Main
  Theorem* (ITP 2015) and Chan's thesis *Primality Testing is Polynomial-time: A Mechanised
  Verification of the AKS Algorithm* (ANU, 2019). The complete formal proof, main theorem and
  run-time bound, in HOL4.
- There is no Lean (3 or 4) formalization of AKS that we could find (GitHub searches for AKS
  primality and for its vocabulary, e.g. "introspective", in Lean code). Nothing to port: HOL4's
  libraries (its own finite-field and polynomial theory) do not translate to Mathlib.

Mathlib supplies what the program side needs: `Chebyshev.two_pow_le_lcmUpto`
(`lcm(1..n) ≥ 2^n` for `n ≥ 7`, the bound that gives a small `r`), `Polynomial.divX`,
`AdjoinRoot.mk_eq_mk`, `Polynomial.eq_zero_of_dvd_of_degree_lt`, `ZMod.pow_card`, `add_pow_char`.
For the main theorem it has cyclotomic polynomials, `orderOf`, `IsPrimitiveRoot`, `GaloisField`
and `AdjoinRoot`, but not the AKS counting argument.

## The variant

On input `n`, with `s = size n` (so `log₂ n < s`) and `R = s^5 + 7`:

1. `n < 2`: composite.
2. Perfect power: for `b = 2 … s`, compute `m = ⌊n^{1/b}⌋` by binary search on bits and reject if
   `m^b = n`. (Powers are capped at `n + 1`, so values stay small.)
3. Find `r ∈ [2, R]` with `n^i mod r ≠ 1` for `1 ≤ i ≤ s²`. Such an `r` exists: otherwise every
   `r ≤ R` divides `∏_{i ≤ s²} (n^i − 1) < 2^{s · s²(s²+1)/2} ≤ 2^{s^5}`, so `2^R ≤ lcm(1..R)` does
   too. If `gcd(r, n) = 1` this says `ord_r(n) > s² > log² n`.
4. Trial division by `a = 2 … min(r, n − 1)`: reject on a divisor.
5. For `a = 1 … r`: check `(X + a)^n ≡ X^n + a (mod X^r − 1, n)`. AKS check `a ≤ ⌊√φ(r) log n⌋`,
   which is `< φ(r) ≤ r` because `φ(r) ≥ ord_r(n) > log² n`; checking all `a ≤ r` avoids
   computing `φ` and square roots.
6. Accept.

Differences from AKS (2004), all harmless: `s` for `log₂ n` (a stronger order condition and more
values of `a`), no early "`n ≤ r` ⇒ prime" exit (a prime passes step 5 for every `r`), and the
first suitable `r`, not necessarily the least.

### Correctness

- Prime `n` passes: a prime is not a perfect power, has no divisor in `[2, n − 1]`, and
  `(X + a)^p = X^p + a^p = X^p + a` in `(ZMod p)[X]` (Frobenius and Fermat).
- Composite `n ≥ 2` fails: if a prime factor `q ≤ r` exists, `q < n` and step 4 rejects.
  Otherwise every prime factor exceeds `r`, so `gcd(n, r) = 1`, and if step 5 passes the AKS main
  theorem (AKS 2004, Lemma 4.3 to Theorem 4.1, the part showing "`n` is a power of `p`") gives
  `n = p^k`; `k ≥ 2` since `n` is composite, and step 2 rejects.

The main theorem is the hypothesis `AKSCore` (below), stated in Mathlib's terms:

```
∀ n r, 2 ≤ n → 2 ≤ r → (∀ i, 1 ≤ i → i ≤ n.size ^ 2 → n ^ i % r ≠ 1) →
  (∀ q, q.Prime → q ∣ n → r < q) →
  (∀ a, 1 ≤ a → a ≤ r → (X ^ r - 1 : (ZMod n)[X]) ∣ (X + C (a : ZMod n)) ^ n - (X ^ n + C (a : ZMod n))) →
  ∃ p k, p.Prime ∧ n = p ^ k
```

It follows from AKS (2004) Section 4: `ord_r(n) > s² > log² n`, `ℓ = ⌊√φ(r) log n⌋ < r < p`.

## Polynomial arithmetic in the program model

Polynomials of degree `< r` with coefficients in `[0, n)` are numbers by Kronecker substitution:
`g ↦ g(x)` with `x = 2^B`, `B = 2 (size r + size n)`, so `x > r² n²`.

- product: one `*`. All coefficients of `g h` are at most `g(1) h(1) ≤ r² n² < x`, so digits
  do not carry.
- fold mod `X^r − 1`: `Q mod x^r + Q div x^r`; coefficients of the fold are again `≤ g(1) h(1)`.
- reduce mod `n`: a loop over the `r` digits, `(F div x^k) mod x mod n`.
- power: square-and-multiply over the bits of `n`, as in `PowMod.lean`.
- comparison: two reduced polynomials are equal iff their encodings are (digits), iff they are
  congruent mod `(X^r − 1, n)` (a nonzero multiple of the monic `X^r − 1` has degree `≥ r`).

The abstract layer is `ℕ[X]` (evaluation at `x` is multiplicative for free; `divX` gives the
digits) mapped to `AdjoinRoot (X^r − 1 : (ZMod n)[X])`.

## Cost

A generic lemma (`Fuel.lean`): if every register a program writes or passes to a call is
below `2^S`, every literal is below `2^S`, and every loop count is at most `K`, the cost is at
most `wt K P · (S · N + 1)²`, with `wt` a static weight (polynomial in `K` of degree the loop
nesting depth) and `N` the largest expression. Cost proofs then need only value bounds, which
follow from the value proofs. Here `K = R` and `S ≈ 2 r B = O(s^6)`, so the cost is a polynomial
in `s`; the degree is crude (one `K` for every loop), but only polylog matters.

## Phases and risk

| Phase | Content | Risk |
|---|---|---|
| 1 | `Fuel`: generic cost from value bounds | LOW |
| 2 | Spec: `aksSpec`, `AKSCore`, correctness from `AKSCore` | LOW |
| 3 | Existence of `r ≤ R` (from `two_pow_le_lcmUpto`) | LOW |
| 4 | Kronecker layer (`ℕ[X]`, digits, fold, reduce, uniqueness) | MEDIUM |
| 5 | Programs: powers with cap, roots, perfect powers, order search, trial division | LOW–MEDIUM (long) |
| 6 | Polynomial programs: multiply, power, check | MEDIUM (long) |
| 7 | Assembly: `aksPrimality (h : AKSCore) : PrimalityProg` | LOW |
| 8 | `AKSCore` itself: introspective numbers, the field `F_p[X]/(h)` with `h` an irreducible factor of `Φ_r`, the group `𝒢` of products of `X + a`, `|𝒢| ≥ C(t + ℓ, t − 1)` and `|𝒢| ≤ n^{√t}` unless `n` is a power of `p` | HIGH: weeks, several thousand lines (Chan's HOL4 proof is much longer than the paper) |

Fallback for phase 8: it stays a hypothesis structure (`AKSCore`), not a `sorry`; everything
else is proved, so discharging it later gives `PrimalityProg` with no other change.

## Status

Phases 1–7 are done, with no `sorry`: `aksPrimality (core : AKSCore) : PrimalityProg`
(`AKS/Uniform/AKSTop.lean`), with `aksProg_eval core n : aksProg.eval [n] = if n.Prime then 1 else 0`
and `aksProg_cost n : aksProg.cost [n] ≤ aksC * (n.size + 1) ^ aksD`, `aksD = 5 · depth aksProg + 20`.
Loop counts are at most `K = 3 (s^5 + 7) + 2 s + 1` and values below `2^S`, `S = O(s^10)`
(`S` bounds `x^r = 2^(B r)` with `r ≤ s^5 + 7`), so the degree is about `5 · depth + 20`.
The `ℕ[X]` helpers stay computable for the sorry gate: `lowP`, `redP` are built from their
support (`mkP`), and `toQ` is a bare `Quot.mk` of `mapZ` (`toQ_def` gives the `AdjoinRoot.mk`
form).

Phase 8 is done too: `aksCore : AKSCore` (`AKS/Uniform/AKSCore.lean`), so
`aksPrimalityProg := aksPrimality aksCore` is a `PrimalityProg` with no hypothesis. The proof is
far shorter than planned (about 300 lines, `AKSIntro.lean`, `AKSField.lean`, `AKSCore.lean`):

- Introspection by evaluation at `r`-th roots of unity in a field `K` of characteristic `p`
  (Lenstra's form): `(η + a)^m = η^m + a` for all `η^r = 1`. No quotient ring `F_p[X]/(h)`, no
  cyclotomic factorization: `K = CyclotomicField r (ZMod p)` has a primitive `r`-th root `ζ`.
  `n/p` is introspective because the Frobenius is injective in a field.
- Subsets, not multisets: all `a < r` are available (the test checks every `a ≤ r`), so the
  `2^(t−1)` products over subsets of `{0, …, t − 2}` already beat `n^⌊√t⌋ < 2^(size(n)⌊√t⌋)`,
  using `t > size(n)²`. Distinct subsets give distinct polynomials by a root at `−a`, no unique
  factorization.
- Upper bound: two of the `(⌊√t⌋ + 1)² > t` numbers `(n/p)^i p^j` agree mod `r`; unless `n` is
  a power of `p` they differ, and all values are roots of `Y^{m₁} − Y^{m₂}`.
