# Toward unconditional uniformity (triaged, 1 January 2027)

`network_isUniform` (`AKS/Uniform/Top.lean`) assumes one thing: `Cramer5Mod8`, a prime
`≡ 5 (mod 8)` within `4 b²` above every `n ≥ 7362` (`b` the bit length). It is used only to find
the primes `q` of the LPS block separators by a polylog scan (`AKS/Uniform/NextPrime.lean`);
primality testing itself is proved (`aksCore`, `AKS/Uniform/AKSCore.lean`). These notes record
what we found about removing it. Not pursued for now.

## Finding primes deterministically: no route

- Deterministic prime finding in time polynomial in `log x` is open. Polymath4 (Tao, Croot,
  Helfgott 2012, "deterministic methods to find primes") did not get close; the best unconditional
  deterministic methods take about `x^{1/2}` time (their result computes the parity of `π(x)` in
  `x^{1/2 − c}`, which does not find a prime).
- GRH gives a prime within about `√x log x`: still exponential in the bit length for a scan.
  Polylog gaps are Cramér strength; we know no weaker standard conjecture that suffices.
- Randomness makes it easy (primes are dense), but the program must be deterministic. The
  strongest unconditional result we know is pseudodeterministic: Chen, Lu, Oliveira, Ren,
  Santhanam (2023), a randomized polynomial-time algorithm outputting a fixed prime with high
  probability, for infinitely many lengths.
- Near-semiprimes are no easier: `ℓ q ≈ x` with `ℓ` fixed needs a prime near `x / ℓ`, and with
  balanced factors a prime near `√x` in a short interval (still exponential; best deterministic
  about `x^{1/4}`). The same holds for any bounded number of prime factors. Numbers with a growing
  number of small prime factors (smooth numbers) are easy.

So within prime finding, `Cramer5Mod8` is about as weak as we can hope for.

## Avoiding primes: LPS with a composite modulus

The prime `q` is needed only so that an LPS Ramanujan graph has a size within `65/64` of every
target. LPS graphs make sense for composite moduli `m`:

- Sardari, *Diameter of Ramanujan graphs and random Cayley graphs* (arXiv:1511.09340, §1.2):
  `X^{p,m}` is the Cayley graph of `PSL₂(ℤ/mℤ)` on the usual `p + 1` LPS generators, for `m` with
  `−1` and `p` squares mod `m` (and `m` odd, coprime to `p`). "Lubotzky [Lub10, Theorem 7.4.3]
  showed that they generate `PSL₂(ℤ/mℤ)` and the associated Cayley graph is a non-bipartite
  Ramanujan graph." The construction "can be modified for every integer q; see [DSV03] or
  [Lub10]". References: Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*
  (Birkhäuser, 2010 reprint); Davidoff, Sarnak, Valette, *Elementary Number Theory, Group Theory
  and Ramanujan Graphs* (2003).
- Mechanism: the eigenvalue bound comes from the Ramanujan bound for weight-2 cusp forms, which
  holds at every level. Not checked: Theorem 7.4.3 itself, and whether non-squarefree `m` needs
  extra care. The projective line over `ℤ/m` is a quotient of the Cayley graph, so it inherits the
  `2√p` bound.
- No search needed: take `m` a product of powers of a fixed set of small primes `≡ 1 (mod 4)` with
  `p` a square mod each. Such products are dense on a log scale (`log 5 / log 13` is irrational),
  so they reach every size within `65/64`; square roots of `−1` and `p` mod `m` come from the
  Chinese remainder theorem, the factorization being known by construction. The depth constant
  would be unchanged.

### State of the formal LPS proof (first look, not a full read)

In `girving/LPS1988Ramanujan-Lean` (our 4.37 port):

- General already: congruence subgroups "at every positive modulus m coprime to p"
  (`Section2/GeneralSpectrumCompositeCongruence.lean`); the step from weight-2 cusp-form Hecke
  eigenvalues to coefficient bounds is stated at any level `N`
  (`Section2/LPSCuspHeckeBound.lean`, premise `CuspHeckeEigenvalueBound N p`).
- Prime-specific: the `Parameters` structures (`GeneralGirthPGLReduction.lean`,
  `GeneralGirthPSLReduction.lean`) carry `q.Prime` and a Legendre-symbol condition; about 79 files
  mention `q` prime; the eigenvalue bound is instantiated at levels `(4q)²` for primes `q`.

The crux: does the repo prove `CuspHeckeEigenvalueBound` at every level, or only at the levels it
uses? Its deepest part (the Picard-scheme and period files, apparently a Weil-type bound) decides.
If level-general, extending to composite `m` is mostly bookkeeping (perhaps weeks); if not, it is
research scale. Next step if revisited: read that part, then estimate.

## Other routes considered

- Expanders at every size (Margulis–Gabber–Galil, zig-zag): much worse spectral gaps, so a much
  larger depth constant.
- Marcus–Spielman–Srivastava bipartite Ramanujan graphs of every size, constructed
  deterministically by Cohen (2016): polynomial time but global, not polylog-uniform.
- Sparse sizes with padding (prime powers in Morgenstern's construction): constant-factor gaps
  between sizes cost constant factors in depth.
