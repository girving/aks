module
/-
  # Uniform Families of Comparator Networks

  `IsUniform N depth`: the networks `N n`, one for every wire count `n`, are explicit and uniform
  with `depth n` parallel steps. Up to swapping comparators on disjoint wires (`NetEquiv`, which
  keeps sorting, depth and size), `N n` is a layered network `L n` of at most `depth n` layers
  such that one fixed program `P`, on inputs `[n, w, τ]`, returns the partner of wire `w` in
  layer `τ` (`0` for none, `j + 1` for wire `j`), and one fixed program `D`, on input `[n]`,
  returns the number of layers, both at cost polylog in `n` and `τ`: at most `c (b + 1)^d` for
  `b` the bit length of `max n τ` (of `n` for `D`).
-/

public import AKS.Uniform.Commute
public import AKS.Uniform.Layered

@[expose] public section

namespace Uniform

/-- The networks `N n` are uniform with `depth n` layers: equivalent to layered networks of at
    most `depth n` layers, whose partners and number of layers fixed programs compute at polylog
    cost. -/
def IsUniform (N : (n : ℕ) → ComparatorNetwork n) (depth : ℕ → ℕ) : Prop :=
  ∃ (L : (n : ℕ) → Layered n) (P D : Prog) (c d : ℕ),
    (∀ n, NetEquiv (L n).net (N n)) ∧
    (∀ n, (L n).layers.length ≤ depth n) ∧
    (∀ n (w : Fin n) τ, P.eval [n, w.val, τ] = encodeWire ((L n).partner τ w) ∧
      P.cost [n, w.val, τ] ≤ c * ((max n τ).size + 1) ^ d) ∧
    (∀ n, D.eval [n] = (L n).layers.length ∧ D.cost [n] ≤ c * (n.size + 1) ^ d)

end Uniform

end
