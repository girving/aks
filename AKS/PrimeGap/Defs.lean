module
/-
  # From GRH to Primes: Definitions

  The files of `AKS/PrimeGap/` marked "Adapted from Banthia (2026)" are modified copies of
  https://github.com/anotb/grh-bridge-lean at `ab0e816` (Apache-2.0); see `NOTICE` in this
  directory. We keep the constants explicit. GRH enters as a hypothesis, so nothing here depends
  on its proof.

  Every file that writes `if χ = 1 then … else …` opens `Classical`, so that all such terms use the
  same instance.
-/

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section


open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace PrimeGap

/-- The Generalized Riemann Hypothesis for Dirichlet L-functions, as nonvanishing. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- `L(s, χ)` if `χ ≠ 1`, and the continuation of `(s - 1) L(s, χ)` if `χ = 1`: an entire function.
Same definition as `New.entireL` (grh `src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean:69`)
and `entireL` (grh-compact `src/Lib/General/NumberTheory/QuadField.lean:31`), restated so that the
bridge imports only Mathlib. -/
def entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

/-- `entireL χ s / s` if `χ = 1`, else `entireL χ s`. Copied from grh
`src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean:177` (Apache-2.0). Used only inside
`Growth.lean`, to transport `norm_regularL_le_linear`. -/
def regularL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  entireL χ s / if χ = 1 then s else 1

/-- `∑_{1 ≤ n ≤ y} a n`. -/
def psiSum (a : ℕ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n

/-- `ψ₁(y) = ∑_{1 ≤ n ≤ y} a n (y - n)`, which is `∫₀^y psiSum a`. -/
def psi1 (a : ℕ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n * ((y : ℂ) - n)

/-- Real-coefficient partial sums (monotonicity sandwich). -/
def psiR (b : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n

/-- Real-coefficient once-integrated sums. -/
def psi1R (b : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n * (y - n)

/-- The difference kernel `K(s) = ((x+h)^{s+1} - x^{s+1}) / (h s (s+1))`, which equals
`(1/h) ∫_x^{x+h} u^s / s du`. The difference is taken before the contour shift:
differencing after the shift only gives `x^{3/4}`. -/
def kernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

/-- The analytic input of the engine, with every constant uniform in the modulus.
`a` are the coefficients, `E` an entire function whose logarithmic derivative gives the Dirichlet
series of `a` up to a simple pole at `1` of residue `ρ`, nonvanishing on `re s > 1/2` (this field
is the only place GRH enters), with growth controlled by `M` (`M = 4N` for characters mod `N`)
and an absolute lower bound on the line `re s = 2` (the Borel–Carathéodory centres). -/
structure BridgeInput (a : ℕ → ℂ) (E : ℂ → ℂ) (ρ : ℂ) (M : ℝ) : Prop where
  coeff_le : ∀ n, ‖a n‖ ≤ Λ n
  differentiable : Differentiable ℂ E
  hasSum : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (ρ / (s - 1) - logDeriv E s)
  ne_zero : ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0
  one_le_M : 1 ≤ M
  growth : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖E s‖ ≤ M * (1 + ‖s‖) ^ 2
  lower : ∀ t : ℝ, 1 / 4 ≤ ‖E (2 + t * I)‖

end PrimeGap

end
