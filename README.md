# AKS sorting network — Lean formalisation

[![comparator](https://github.com/girving/aks/actions/workflows/comparator.yml/badge.svg)](https://github.com/girving/aks/actions/workflows/comparator.yml)

A formal verification of the Ajtai–Komlós–Szemerédi (1983) `O(n log n)` sorting network
construction in [Lean 4](https://lean-lang.org/) with
[Mathlib](https://github.com/leanprover-community/mathlib4), using the Seiferas (2009)
separator-based correctness proof and the Lubotzky–Phillips–Sarnak (1988) Ramanujan graphs.
All code and proofs were written by Claude Code + Claude Opus 4.6 and Opus 5.5, with extensive human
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

The sorting network is a computable `def`. Conditional on a Cramér-type conjecture and fast
primality testing, the network is also uniform: a single polylog-time program takes `n`, a wire
`w`, and a layer `t` to its comparator partner (`AKS/Uniform/`).

```lean
/-- One program computes each wire's partner at polylog cost, in at most 2095 ⌈log₂ n⌉ layers -/
theorem network_isUniform (pr : PrimalityProg) (hg : CramerFiveMod8) :
    IsUniform network (fun n ↦ 2095 * Nat.clog 2 n)
```

The two assumptions are about computing the network quickly, not about which network it is: the
uniform network is the same `network n`, up to swapping comparators on disjoint wires.

- `PrimalityProg`: a primality test at polylog cost. This is true by Agrawal, Kayal and Saxena
  (2004); `aksPrimality` builds one from their main theorem, which is not yet formalised.
- `CramerFiveMod8`: above every `n ≥ 7362` there is a prime `≡ 5 (mod 8)` within `4 b²`, where
  `b` is the bit length of `n`. This is a Cramér-type conjecture, checked to `10¹²`.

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
LPS Ramanujan graph → block halvers (sort runs, merge along edges, expander mixing)
    → (γ,ε)-separators (prefix-doubling) → bag-tree sorting → O(log n) depth
```

The LPS bound and GRH come from large external Lean developments, which aks reaches only
through [`AKS/Deps/`](AKS/Deps/). The earlier Margulis–Gabber–Galil path is still in the
codebase, as the fallback for halvers with `ε < 1/2025`.

Batcher's bitonic sort ([`Bitonic/`](AKS/Bitonic/)) handles inputs smaller than 1024,
and is used as a finish-up step after bag-tree sorting.

## Depth constants

The depth bound is `(network n).depth ≤ C · ⌈log₂ n⌉` where C is a computable constant:

| Date | C | Change |
|---|---|---|
| 6 March 2026 | 1.41 × 10⁶⁴ | Initial proof, unoptimised MGG path |
| 30 December 2026 | 72039 | LPS Ramanujan graphs and block halvers |
|  | 26730 | Seiferas parameters retuned with the halvers |
| 31 December 2026 | 24057 | Separators with disjoint prefix and suffix halvers |
|  | 21425 | Parameters retuned for the new separator |
|  | 3460 | Separators made directly from one LPS block network |
|  | 3055 | Damped rounding in the separator's mixing argument |
|  | 2724 | A different LPS degree in each merge round |
|  | 2095 | Odd bag counts charged against the items above them |

The first constant came from **repeated graph squaring**: the MGG expander has spectral
gap ≤ 5√2/8 ≈ 0.884, too weak for direct use as a halver, so we squared it 6 times,
giving degree 8⁶⁴ ≈ 6.3 × 10⁵⁷.

The current constant uses the Lubotzky–Phillips–Sarnak (1988) Ramanujan graphs with
`p = 113`, whose spectral gap `2√113/114 ≈ 0.19` needs no squaring, and a **block halver**:
sort runs of `114 · J` wires, then merge them `4` times along the graph's edges. That
gives a `1/800`-halver of depth `686` on every even number of wires. Separators with
`γ = ε = 1/100` use `15` halver layers, and the bag tree takes `7` separator stages per level:
`7 · 15 · 686 + 9 = 72039`.

The third constant retunes everything together, with an exact search over the Seiferas
parameters and the halver configuration ([`docs/constants.md`](docs/constants.md)):

- Separators recounted: the prefix and suffix halvers at one level run in parallel unless they
  overlap, which happens at most once, so a separator costs its number of levels plus `3` halver
  layers.
- The condition `γ A² ≥ 1` is gone: convergence uses `max(γ, 1/A²)`, which adds a constant
  number of stages and so costs nothing per level.
- The number of stages per level is a rational `sa/sb` with `ν^sa (2A)^sb ≤ 1`, not its ceiling.
- With `A = 91/8`, `γ = 1/256`, `ε = 1/225` and `ν = 497/1250`, separators use `10` halver
  layers of error `1/2025`, and the bag tree takes `1223/361 ≈ 3.39` stages per level.
- The halvers use `p = 509` with `3` merge rounds, depth `789`:
  `⌈(1223/361) · 10 · 789⌉ = 26730`.

The fourth constant rebuilds the separator. Seiferas halves prefixes of length `2^k ⌊γ n⌋`;
rounding forces one level whose prefix and suffix overlap, costing two halver layers. Instead,
level `i` halves the prefix and suffix of length `⌈m / 2^i⌉` (never below `⌊γ · 2m⌋`), cut down
from a halver on twice the next length when the length is odd. These never overlap, so each
level costs one halver layer, and a separator needs the least `L` with `2^(L+1) γ > 1` levels
after the full halver: `9` layers at `γ = 1/256`, giving `⌈(1223/361) · 9 · 789⌉ = 24057`.
Below a fixed size (`256` wire pairs here) the separator sorts instead.

The fifth constant retunes for the new separator. With `γ = 1/255`, just above `1/256`, a
separator needs `7` levels after the full halver, so `8` halver layers; `ε = 8/2025` keeps each
halver at error `1/2025`, and `ν = 3983/10000` gives `1300/383 ≈ 3.39` stages per level:
`⌈(1300/383) · 8 · 789⌉ = 21425`. The stage ratio rises slightly, so the size constant moves
from `10692` to `10713`.

The sixth constant replaces the separator's chain of halvers with a single block network. The
expander mixing argument behind the block halver works at any threshold `γ`, not just `1/2`:
the same network of sorted runs merged along the graph's edges is a `(γ, ε)`-separator once
`(1 − γ) β^{2T} + 4ε(Tδ + σ) ≤ 4ε²γ`, where `β` is the graph's spectral bound. A separator then
costs one block network instead of `8` halvers, and `γ` and `ε` cost only logarithmically.
With `p = 241`, `4` merge rounds and runs of up to `2^19` wires, one network has depth `1130`
and is a `(γ, 347/100000)`-separator for every `γ ≥ 1/342`. With `A = 209/16` and
`ν = 689/2000` the bag tree takes `297/97 ≈ 3.06` stages per level:
`⌈(297/97) · 1130⌉ = 3460`.

The seventh constant sharpens the separator's mixing argument in two ways. Each merge round
rounds a block's density by up to `δ ≈ D / (2 D J)`, and the old bound added these up as a shift
`T δ`. But the rounding errors sum to zero, since the network only moves zeros around, so the
walk contracts each round's error by every later round: in `ℓ²` they add up to only
`δ (β + β² + …)`, with just the last round's `δ` left as a shift. Small densities, where the
`ℓ²` bound does not shrink, keep the old bound; in between, the condition is a convex quadratic
in the density, so it is checked at its two ends. Second, the padding rows were charged twice:
once in the threshold row, once as a density shift. With both changes, `p = 241`, `4` merge
rounds and runs of up to `2^16` wires give a network of depth `956` that is a
`(γ, 3967/1000000)`-separator for every `γ ≥ 1/300`. With `A = 49/4` and `ν = 147/400` the bag
tree takes `278/87 ≈ 3.20` stages per level: `⌈(278/87) · 956⌉ = 3055`.

The eighth constant lets each merge round use its own LPS graph. Early rounds face a large
deviation, so they use a high degree whose spectral bound `2√p/(p+1)` is small; later rounds
only clean up and can use cheaper low degrees. A block no longer needs a multiple of every
degree as its row count: row `r` takes edge `r mod (p + 1)`, the merger handles runs of unequal
length, and the rounding error of a round grows only to `(p + 2)/(2R)` on `R` rows. With degrees
`4094, 510, 62, 62` on up to `2^23` rows, one network has depth `903` and is a
`(γ, 33245/10⁷)`-separator for every `γ ≥ 1/359`. With `A = 215/16` and `ν = 1679/5000` the bag
tree takes `941/312 ≈ 3.02` stages per level: `⌈(941/312) · 903⌉ = 2724`.

The ninth constant sharpens the capacity bound. When a bag's children hold an odd number of
items, each child sends one middle item back up, and Seiferas charges a whole item against
the smallest capacity, `A`, so `ν` paid `2/A` for it. But the counts at each level are the same
in every bag, and the network conserves items, so an odd child count forces the levels above to
hold at least `2^(l+1)` items, which their capacities only allow when `cap ≥ 2(2A − 1)`. The odd
items then cost `1/(2A − 1)`, not `2/A`, and bags with leaf children can use the stopping rule's
`cap ≥ ν/γc` instead of `cap ≥ A`. With the same separator network, retuned to
`(γ, 21694/10⁷)` at `γ = 1/202`, `A = 35/4` and `ν = 182/625` take `58/25 = 2.32` stages per
level: `⌈(58/25) · 903⌉ = 2095`.

The halver's depth is all Batcher sorting and merging inside blocks: the expander's edges cost
nothing, and the block size depends on `ε`, not on `n`.

The LPS graphs need a prime `q ≡ 1 (mod 4)` near every size; we take `q ≡ 5 (mod 8)`, for
which `±2^((q−1)/4)` are the square roots of `−1`, so the graphs are explicit. We get one within
a factor of `65/64` from the Generalized Riemann Hypothesis, which has a formal Lean proof
([`riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis)),
with explicit constants adapted from Banthia's
[`grh-bridge-lean`](https://github.com/anotb/grh-bridge-lean), and 3,699 chained Lucas
primality certificates below `2^96`.

## Contributions welcome

There are several paths to improving the constant:

- Cheaper sorting and merging inside the halver's blocks, which is all of its depth
- Generalising the bag tree to any `n`, instead of building on `2^⌈log₂ n⌉` wires
- Merging only enough to balance each block in the intermediate rounds, rather than fully sorting
- Removing the two extra terms in the bag tree's `j = 1` constraint, which are not in the paper
- Paterson's (1990) construction achieves depth < 6100 log n; Seiferas claims ~49 log n

Other extensions:

- Making the uniformity result unconditional: formalising the main theorem of the AKS primality
  test, and replacing the Cramér-type gap conjecture by a provable one (GRH gives gaps of order
  `√n log n`, too long for a polylog scan)

## Directory structure

```
AKS/                    Main formalisation (68 Lean files)
  Seiferas.lean         Top-level assembly: network, network_sorts, network_depth_le
  Sort/                 Comparator networks, 0-1 principle, monotonicity
  Bitonic/              Batcher's bitonic sort (small inputs)
  Graph/                Regular graphs, spectral gap, squaring, contraction
  MGG/                  Margulis–Gabber–Galil 8-regular expander
  Halver/               ε-halvers: Tanner bound, expander mixing, MGG→halver bridge
  Separator/            (γ,ε)-separators: prefix-doubling construction from halvers
  Bags/                 Bag-tree sorting: network, sizes, stranger bounds, depth
  ZigZag/               Zig-zag product, RVW inequality (not used in main path)
  Konig/                König's theorem (matching for scatter embedding)
  Misc/                 Fin arithmetic helpers
Random/                 Base expander certificates (optional, not needed for main proof)
docs/                   Papers, design docs, proof visualisation
scripts/                Build helpers, sorry audit, visualisation updater
rust/                   Empirical testing of theorem statements
```

## Alternative path: zig-zag product with certified base expander

The codebase also contains a fully proved **zig-zag product** construction
([`ZigZag/`](AKS/ZigZag/)) following Reingold–Vadhan–Wigderson (2002), with:

- Zig-zag graph product and walk operators ([`ZigZag/Operators.lean`](AKS/ZigZag/Operators.lean))
- RVW spectral bound: fully proved quadratic inequality ([`ZigZag/RVWInequality.lean`](AKS/ZigZag/RVWInequality.lean),
  [`ZigZag/RVWBound.lean`](AKS/ZigZag/RVWBound.lean))
- Iterated zig-zag families with spectral gap bounds ([`ZigZag/Expanders.lean`](AKS/ZigZag/Expanders.lean))

This path requires a **certified base expander** — a specific small graph with a verified
spectral gap. The [`Random/`](Random/) library implements this using
[davidad's triangular-inverse method](https://x.com/davidad/status/2022316806094913669)
for certifying spectral gaps of concrete graphs. The certificate is generated by an
`O(n³)` dense BLAS computation in [Rust](rust/certificate.rs), and the certificate check is `O(n²)` in Lean
via `native_decide` (~100M arithmetic operations for the 65536-vertex, 12-regular graph).

We chose **not** to use this path for the main proof because:

1. **`native_decide` extends the trust boundary.** It introduces the `Lean.ofReduceBool`
   and `Lean.trustCompiler` axioms, trusting Lean's native code generator to correctly
   implement Lean semantics. The MGG path avoids this entirely.
2. **Large certificate data.** The base expander certificate is ~8 GB, requiring C FFI
   (`mmap`) to load efficiently. This is engineering complexity outside the proof.
3. **The MGG expander is simpler.** The MGG construction is a clean mathematical
   definition with a fully formal spectral bound — no external data or native
   evaluation needed.

The certificate infrastructure ([`Random/Cert/`](Random/Cert/), [`Random/Bridge/`](Random/Bridge/), [`Random/Concrete/`](Random/Concrete/))
is fully proved.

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

**Warning:** `lake build` (without arguments) also builds the `Random` library, which
downloads multi-gigabyte certificates and takes significantly longer. Use
`lake build AKS` to check just the core proof.

```bash
lake build            # Builds AKS + Random (downloads ~8 GB certificate data)
lake build AKS Random # Same as above, explicit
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

The optional [`Random/`](Random/) library (base expander certificates) additionally uses
`native_decide` and C FFI for loading large certificate data. See
[`docs/trust.md`](docs/trust.md) for the complete trust analysis.

## Resources

- **[Proof dependency graph](https://girving.github.io/aks/)** — Interactive visualisation (not carefully checked)
- **[CLAUDE.md](CLAUDE.md)** — Development guide and accumulated proof tactics
- **[LICENSE](LICENSE)** — Apache 2.0
