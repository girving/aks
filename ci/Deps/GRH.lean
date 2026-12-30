module
/-
  # Generalized Riemann Hypothesis: Interface

  **CI stub.** GitHub CI replaces `AKS/Deps/GRH.lean` with this file (`scripts/ci-stub-deps`),
  so that CI need not build the GRH development. The result is `sorry`. Local builds use the real
  file.

  The real file is the only file of this library that imports the formalization of the Generalized Riemann
  Hypothesis (https://github.com/girving/riemann-hypothesis, the community edition), which in turn
  uses Tau Ceti. That import is private: files importing this one see a statement in Mathlib's
  terms and never load the proof.

  Key result:
  - `GRH.LFunction_ne_zero`: `L(s, χ) ≠ 0` for `Re s > 1/2`, except at the pole `s = 1`, `χ = 1`
-/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

/-- The Generalized Riemann Hypothesis for Dirichlet characters of every modulus. -/
theorem GRH.LFunction_ne_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 / 2 < s.re) (h : χ ≠ 1 ∨ s ≠ 1) : DirichletCharacter.LFunction χ s ≠ 0 :=
  sorry

end
