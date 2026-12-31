module
/-
  # Uniform O(log n)-Depth Sorting Networks

  `network_isUniform`: the sorting network `network n` (`AKS/Seiferas.lean`) is explicit and
  uniform with `2095 ⌈log₂ n⌉` layers (`IsUniform`). Witnesses: the layered network
  `topLayered`, equal to `network n` up to swapping comparators on disjoint wires
  (`topLayered_equiv`), with at most `2095 ⌈log₂ n⌉` layers, the depth bound of `network n`
  (`topLayered_length_le`); the program `topProg`, which on
  `[n, w, τ]` returns the partner of wire `w` in layer `τ` (`topProg_spec`); the program
  `topDepthProg`, which returns the number of layers (`topDepthProg_spec`); costs at most
  `topC (b + 1)^topD`.

  Two assumptions, neither formalized here:
  - `PrimalityProg`: a primality test at polylog cost. True by Agrawal, Kayal, Saxena,
    *PRIMES is in P* (2004); `aksPrimality` (`AKSTop.lean`) builds one from the paper's main
    theorem, `AKSCore`, which is not formalized.
  - `CramerFiveMod8`: above every `n ≥ 7362` there is a prime `≡ 5 (mod 8)` within `4 b²`,
    `b` the bit length of `n`. A Cramér-type conjecture, checked to `10^12`
    (`rust/prime-gaps-5mod8.rs`).
  Both are used only to compute the primes of the block separators (`NextPrime.lean`).
-/

public import AKS.Uniform.SeiferasLayers
public import AKS.Uniform.NextPrimeCost
public import AKS.Uniform.IsUniform

@[expose] public section

namespace Uniform

variable (pr : PrimalityProg) (hg : CramerFiveMod8)

/-- The next-prime program built from the two assumptions. -/
def topPrime : NextPrimeProg := pr.nextPrimeProg hg

/-- The layered sorting network on `n` wires. -/
def topLayered (n : ℕ) : Layered n := Core.allLayered (topPrime pr hg) n

/-- The layered sorting networks as a uniform family with parameters `[n]`. -/
def topFamily : Family (fun n ↦ n) (topLayered pr hg) (fun n ↦ [n]) :=
  Core.allFamily (topPrime pr hg)

/-- The partner program: on `[n, w, τ]`, the partner of wire `w` in layer `τ`. -/
def topProg : Prog := (topFamily pr hg).partnerProg

/-- The depth program: on `[n]`, the number of layers. -/
def topDepthProg : Prog := (topFamily pr hg).depthProg

/-- The cost constant, as the combinators give it from `pr.c` and `pr.d`. -/
def topC : ℕ := (topFamily pr hg).c

/-- The cost degree, as the combinators give it from `pr.d`. -/
def topD : ℕ := (topFamily pr hg).d

/-- The layered network is `network n` up to swapping comparators on disjoint wires. -/
theorem topLayered_equiv (n : ℕ) : NetEquiv (topLayered pr hg n).net (network n) :=
  Core.allLayered_equiv _ n

/-- The layered network has at most `2095 ⌈log₂ n⌉` layers, the depth bound of `network n`. -/
theorem topLayered_length_le (n : ℕ) : (topLayered pr hg n).layers.length ≤ 2095 * Nat.clog 2 n :=
  Core.allLayered_length_le _ n

theorem maxIn_partner_inputs {n w τ : ℕ} (hw : w < n) : maxIn (n :: [n] ++ [w, τ]) = max n τ := by
  simp only [maxIn, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil]
  omega

theorem maxIn_depth_inputs (n : ℕ) : maxIn (n :: [n]) = n := by
  simp only [maxIn, List.foldr_cons, List.foldr_nil]
  omega

/-- The partner program returns the partner of wire `w` in layer `τ`, at polylog cost. -/
theorem topProg_spec (n : ℕ) (w : Fin n) (τ : ℕ) :
    (topProg pr hg).eval [n, w.val, τ] = encodeWire ((topLayered pr hg n).partner τ w) ∧
    (topProg pr hg).cost [n, w.val, τ] ≤ topC pr hg * ((max n τ).size + 1) ^ topD pr hg := by
  refine ⟨(topFamily pr hg).partner_eval n w τ, ?_⟩
  have h := (topFamily pr hg).partner_cost n w τ
  rwa [maxIn_partner_inputs w.isLt] at h

/-- The depth program returns the number of layers, at polylog cost. -/
theorem topDepthProg_spec (n : ℕ) :
    (topDepthProg pr hg).eval [n] = (topLayered pr hg n).layers.length ∧
    (topDepthProg pr hg).cost [n] ≤ topC pr hg * (n.size + 1) ^ topD pr hg := by
  refine ⟨(topFamily pr hg).depth_eval n, ?_⟩
  have h := (topFamily pr hg).depth_cost n
  rwa [maxIn_depth_inputs] at h

end Uniform

/-- **The sorting network is uniform.** `network n` (`AKS/Seiferas.lean`: sorts, depth
    `≤ 2095 ⌈log₂ n⌉`, size `≤ 1048 n ⌈log₂ n⌉`) is, up to swapping comparators on disjoint
    wires, a layered network of at most `2095 ⌈log₂ n⌉` layers whose partners one fixed program
    computes from `[n, w, τ]` at cost polylog in `n` and `τ` (`Uniform.IsUniform`; witnesses
    `Uniform.topLayered`, `Uniform.topProg`, `Uniform.topDepthProg`, `Uniform.topC`,
    `Uniform.topD`). Two assumptions: `PrimalityProg`, a polylog-cost primality test (true by
    Agrawal–Kayal–Saxena (2004); `aksPrimality` in `AKSTop.lean` builds one from the paper's main
    theorem `AKSCore`, not formalized), and `CramerFiveMod8`, a Cramér-type gap bound for primes
    `≡ 5 (mod 8)` (checked to `10^12`). -/
theorem network_isUniform (pr : Uniform.PrimalityProg) (hg : Uniform.CramerFiveMod8) :
    Uniform.IsUniform network (fun n ↦ 2095 * Nat.clog 2 n) :=
  ⟨Uniform.topLayered pr hg, Uniform.topProg pr hg, Uniform.topDepthProg pr hg, Uniform.topC pr hg,
    Uniform.topD pr hg, Uniform.topLayered_equiv pr hg, Uniform.topLayered_length_le pr hg,
    Uniform.topProg_spec pr hg, Uniform.topDepthProg_spec pr hg⟩

end
