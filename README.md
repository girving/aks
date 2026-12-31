# AKS sorting network — Lean formalisation

[![comparator](https://github.com/girving/aks/actions/workflows/comparator.yml/badge.svg)](https://github.com/girving/aks/actions/workflows/comparator.yml)

A formal verification of the Ajtai–Komlós–Szemerédi (1983) `O(n log n)` sorting network
construction in [Lean 4](https://lean-lang.org/) with
[Mathlib](https://github.com/leanprover-community/mathlib4), using the Seiferas (2009)
separator-based correctness proof and the Lubotzky–Phillips–Sarnak (1988) Ramanujan graphs.
All code and proofs were written by Claude Code + Claude Opus 4.6 and Opus 5.5, with human
hand-holding throughout.

The toplevel results in [`AKS/Seiferas.lean`](AKS/Seiferas.lean) are:

```lean4
/-- Seiferas's network for large `n`, bitonic sort for small `n` -/
def network (n : ℕ) : ComparatorNetwork n :=
  ...  -- Here be dragons 🐉

/-- We correctly sort all inputs -/
theorem network_sorts (n : ℕ) : (network n).Sorts

/-- Our network has `O(log n)` depth -/
theorem network_depth_le (n : ℕ) :
    (network n).depth ≤ 2095 * Nat.clog 2 n

/-- Our network has `O(n log n)` size -/
theorem network_size_le (n : ℕ) :
    (network n).size ≤ 1048 * n * Nat.clog 2 n
```

The size bound is `n/2` times the depth bound: each layer has at most `n/2` comparators.

The sorting network is a computable `def`. Conditional on a Cramér-type conjecture, the network
is also uniform: a single polylog-time program takes `n`, a wire `w`, and a layer `t` to its
comparator partner (`AKS/Uniform`).

```lean
/-- One program computes each wire's partner at polylog cost, in at most `2095 ⌈log₂ n⌉` layers -/
theorem network_isUniform (hg : Cramer5Mod8) :
    IsUniform network (fun n ↦ 2095 * Nat.clog 2 n)
```

The assumption is about computing the network quickly, not about which network it is: the
uniform network is the same `network n`, up to swapping comparators on disjoint wires.
`Cramer5Mod8` says that above every `n ≥ 7362` there is a prime `≡ 5 (mod 8)` within
`4⌈log₂ (n+1)⌉²`. This is a Cramér-type conjecture, checked to `10¹²`.

The program is in a cost model where `+`, `−`, comparisons and bit length cost the operands' bit
lengths and `×`, `/`, `mod` the product of them.

## Proof outline

The construction follows these papers:

1. **Ajtai, Komlós, Szemerédi** (1983): the original construction showing that
   expander-based ε-halvers yield `O(log n)`-depth sorting networks.

2. **Seiferas** (2009): replaces the AKS tree-distance wrongness argument with
   (γ,ε)-separators and a single potential function (stranger counting in a bag tree),
   giving a cleaner correctness proof.

3. **Lubotzky, Phillips, Sarnak** (1988): explicit `(p+1)`-regular Ramanujan graphs with
   spectral gap `2√p/(p+1)`, the best possible. We use the Lean formalisation
   [`LPS1988Ramanujan-Lean`](https://github.com/xliu2022/LPS1988Ramanujan-Lean), ported to
   Lean 4.37.0 ([branch](https://github.com/girving/LPS1988Ramanujan-Lean/tree/lean-4.37.0)).

4. **Margulis** (1973) / **Gabber–Galil** (1981): an explicit 8-regular expander on
   (ℤ/nℤ)² with spectral gap ≤ 5√2/8, our original base expander.

The key proof path is:

```
LPS Ramanujan graphs → (γ,ε)-separators (sort blocks, merge along edges, expander mixing)
    → bag-tree sorting → O(log n) depth
```

The LPS bound and GRH come from large external Lean developments, which aks reaches only
through [`AKS/Deps`](AKS/Deps). The earlier Margulis–Gabber–Galil path is still in the
codebase, as the fallback for halvers with `ε < 1/2025`.

Batcher's bitonic sort ([`Bitonic`](AKS/Bitonic)) handles inputs smaller than 1024,
and is used as a finish-up step after bag-tree sorting.

## Depth constants

The depth bound is `(network n).depth ≤ C · ⌈log₂ n⌉` where C is a computable constant:

| Date | C | Change |
|---|---|---|
| 6 March 2026 | 1.41 × 10⁶⁴ | Initial proof, unoptimised MGG path |
| 30 December 2026 | 72039 | LPS Ramanujan graphs and block halvers |
|  | 26730 | Retuned Seiferas parameters |
| 31 December 2026 | 24057 | Separators with disjoint prefix/suffix halvers |
|  | 3460 | Separators made from one LPS block network |
|  | 3055 | Damped rounding in the separator mixing argument |
|  | 2724 | A different LPS degree per merge round |
|  | 2095 | Odd bag counts charged to items above them |

The first constant came from **repeated graph squaring**: the MGG expander has spectral
gap ≤ 5√2/8 ≈ 0.884, too weak for direct use as a halver, so we squared it 6 times,
giving degree 8⁶⁴ ≈ 6.3 × 10⁵⁷.

The current constant uses the Lubotzky–Phillips–Sarnak (1988) Ramanujan graphs, whose spectral
gap `2√p/(p+1)` is small enough to use without squaring. We build a separator directly from
these graphs, without going through halvers: split the wires into blocks of at most `2²³`, sort
each block, then do `4` rounds of merging between blocks along the edges of LPS graphs of degree
`4094`, `510`, `62` and `62`. The first round needs a high degree to remove most of the error,
and later rounds can use cheaper, lower degrees. The initial sort has depth `276` and the merges
have depths `210`, `171`, `123` and `123`, for a total of `903`. This gives a `(γ, ε)`-separator
for all `γ ≥ 1/202`, with `ε ≈ 1/461`. The bag tree uses `58/25 = 2.32` separator stages per
level, so the constant is `⌈(58/25) · 903⌉ = 2095`.

The LPS graphs need a prime `q ≡ 1 (mod 4)` near every size; we take `q ≡ 5 (mod 8)`, for
which `±2^((q−1)/4)` are the square roots of `−1`, so the graphs are explicit. We get one within
a factor of `65/64` from the Generalized Riemann Hypothesis, which has a formal Lean proof
([`riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis)),
with explicit constants adapted from Banthia's
[`grh-bridge-lean`](https://github.com/anotb/grh-bridge-lean), and 3,699 chained Lucas
primality certificates below `2^96`.

## Contributions welcome

There are several paths to improving the constant:

- Cheaper sorting and merging inside the separator's blocks, which is all of its depth
- Generalising the bag tree to any `n`, instead of building on `2^⌈log₂ n⌉` wires
- Merging only enough to balance each block in the intermediate rounds, rather than fully sorting
- A stronger bag-tree invariant that limits which side a bag's strangers are on, which could remove
  the `γ/A` term from the `j = 1` constraint (about 11% of the constant)

Other extensions:

- Make the uniformity result unconditional: replace the Cramér-type gap conjecture by a
  provable one (GRH gives gaps of order `√n log n`, too long for a polylog scan)

## Directory structure

```
AKS/                    Main formalisation
  Seiferas.lean         Top-level assembly: network, network_sorts, network_depth_le
  Axioms.lean           Axiom checks for the main theorems
  Sort/                 Comparator networks, 0-1 principle, depth
  Bitonic/              Batcher's bitonic sort
  Graph/                Regular graphs, spectral gap, LPS graphs
  Separator/            (γ,ε)-separators: block networks on LPS graphs
  Bags/                 Bag-tree sorting: network, sizes, stranger bounds, depth
  PrimeGap/             Primes 5 mod 8 near every size, from GRH and Lucas certificates
  Uniform/              Uniformity: comparator partners by a polylog-time program
  Deps/                 Interfaces to the external LPS and GRH proofs
  Halver/               ε-halvers: block halvers, expander mixing, Tanner bound
  MGG/                  Margulis–Gabber–Galil 8-regular expander (fallback halvers)
  Konig/                König's edge colouring theorem (fallback halvers)
  ZigZag/               Zig-zag product, RVW inequality (not used in main path)
  Misc/                 Fin, floor, logarithm and list helpers
ci/                     Stubs for the LPS and GRH proofs, used by GitHub CI
docs/                   Papers, design docs, proof visualisation
scripts/                Build helpers, sorry audit, visualisation updater
rust/                   Parameter searches and empirical tests of theorem statements
```

## Alternative path: zig-zag product

The codebase also contains a fully proved **zig-zag product** construction
([`ZigZag/`](AKS/ZigZag/)) following Reingold–Vadhan–Wigderson (2002), with:

- Zig-zag graph product and walk operators ([`ZigZag/Operators.lean`](AKS/ZigZag/Operators.lean))
- RVW spectral bound: fully proved quadratic inequality ([`ZigZag/RVWInequality.lean`](AKS/ZigZag/RVWInequality.lean),
  [`ZigZag/RVWBound.lean`](AKS/ZigZag/RVWBound.lean))
- Iterated zig-zag families with spectral gap bounds ([`ZigZag/Expanders.lean`](AKS/ZigZag/Expanders.lean))

The main proof does not use this path, which would also need a small base expander with a proved
spectral gap.

## References

- **Ajtai, Komlós, Szemerédi** (1983). "An O(n log n) sorting network."
  *STOC '83*, pp. 1–9.
  [ACM DL](https://dl.acm.org/doi/10.1145/800061.808726)

- **Seiferas** (2009). "A simpler proof that an O(n log n) sorting network sorts in
  O(n log n) time."
  [ACM DL](https://dl.acm.org/doi/10.5555/3118778.3119194)

- **Paterson** (1990). "Improved sorting networks with O(log N) depth."
  *Algorithmica* 5(1), 75–92.
  [Springer](https://doi.org/10.1007/BF01840378)

- **Reingold, Vadhan, Wigderson** (2002). "Entropy waves, the zig-zag product, and new
  constant-degree expanders." *Annals of Mathematics* 155(1), 157–187.
  [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)

- **Margulis** (1973). "Explicit constructions of expanders."
  *Problemy Peredači Informacii* 9(4), 71–80.

- **Gabber, Galil** (1981). "Explicit constructions of linear-sized superconcentrators."
  *JCSS* 22(3), 407–420.
  [ScienceDirect](https://doi.org/10.1016/0022-0000(81)90040-4)

- **Tanner** (1984). "Explicit concentrators from generalized N-gons."
  *SIAM J. Algebraic Discrete Methods* 5(3), 287–293.
  [SIAM](https://doi.org/10.1137/0605030)

- **Batcher** (1968). "Sorting networks and their applications."
  *AFIPS '68*, pp. 307–314.
  [ACM DL](https://doi.org/10.1145/1468075.1468121)

- **Goodrich** (2014). "Zig-zag sort: A simple deterministic data-oblivious sorting
  algorithm running in O(n log n) time."
  [arXiv:1403.2777](https://arxiv.org/abs/1403.2777)

- **Lean 4** — de Moura, Ullrich (2021). "The Lean 4 theorem prover and programming
  language." *CADE-28*.
  [GitHub](https://github.com/leanprover/lean4)

- **Mathlib** — The Mathlib community (2020). "The Lean mathematical library."
  *CPP '20*.
  [GitHub](https://github.com/leanprover-community/mathlib4)

## Setup

Requires [elan](https://github.com/leanprover/elan) (Lean version manager).

```bash
# Linux
curl https://elan.dev/install.sh -sSf | sh

# macOS
brew install elan-init
```

## Building

```bash
lake exe cache get    # Download prebuilt Mathlib oleans (required after clone/clean)
lake build AKS        # Build the core proof
```

## Trusted codebase

The core proof ([`AKS/`](AKS/)) depends only on Lean's standard axioms,
as checked by `#guard_msgs in #print axioms` in [`AKS/Axioms.lean`](AKS/Axioms.lean).

[`Challenge.lean`](Challenge.lean) and [`challenge.json`](challenge.json) can be used to
check the proof using [comparator](https://github.com/leanprover/comparator), which
(successfully) reruns the generated proof terms through the Lean checker and
[nanoda](https://github.com/ammkrn/nanoda_lib) (use nanoda's master branch, not the
debug branch that comparator suggests):

```bash
% lake env ~/comparator/.lake/build/bin/comparator challenge.json
...
Running nanoda kernel on solution
Nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

## Resources

- **[Proof dependency graph](https://girving.github.io/aks/)** — Interactive visualisation (not carefully checked)
- **[CLAUDE.md](CLAUDE.md)** — Development guide and accumulated proof tactics
- **[LICENSE](LICENSE)** — Apache 2.0
