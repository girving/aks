module
/-
  # Layered Networks and Uniform Families

  A `Layer` gives each wire at most one partner; its comparators are pairwise disjoint. A
  `Layered` network is a list of layers, so its depth is at most its number of layers
  (`Layered.depth_le`).

  `Family wires N enc` says the layered networks `N i` on `wires i` wires are uniform: one
  program reads `enc i ++ [w, τ]` and returns the partner of wire `w` in layer `τ` (`0` for
  none, `j + 1` for wire `j`), and another returns the number of layers, both at cost
  polylog in the wire count and the inputs. The component networks of the sorting network each
  get their own `Family`, so changing one component does not touch the others' proofs.
-/

public import AKS.Sort.Depth
public import AKS.Uniform.Prog

@[expose] public section

namespace Uniform

variable {n : ℕ}

/-! **Layers** -/

/-- One layer: each wire has at most one partner, partners are mutual, and no wire is its own
    partner. The smaller wire of a pair takes the minimum. -/
structure Layer (n : ℕ) where
  partner : Fin n → Option (Fin n)
  symm : ∀ i j, partner i = some j → partner j = some i
  irrefl : ∀ i, partner i ≠ some i

/-- The comparator a layer places at wire `i`, if `i` is the smaller end of its pair. -/
def Layer.comparator (L : Layer n) (i : Fin n) : Option (Comparator n) :=
  match L.partner i with
  | some j => if h : i < j then some ⟨i, j, h⟩ else none
  | none => none

/-- The comparators of a layer, in wire order. -/
def Layer.comparators (L : Layer n) : List (Comparator n) :=
  (List.finRange n).filterMap L.comparator

theorem Layer.comparator_eq_some {L : Layer n} {i : Fin n} {c : Comparator n}
    (h : L.comparator i = some c) : c.i = i ∧ L.partner i = some c.j := by
  unfold Layer.comparator at h
  split at h
  · rename_i j hj
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, hj⟩
    · simp at h
  · simp at h

/-- A layer's comparators are pairwise disjoint. -/
theorem Layer.isParallel (L : Layer n) : IsParallelLayer L.comparators := by
  unfold IsParallelLayer Layer.comparators
  refine (List.pairwise_lt_finRange n).filterMap _ ?_
  intro a a' haa' c hc c' hc' hov
  obtain ⟨hci, hcj⟩ := L.comparator_eq_some hc
  obtain ⟨hci', hcj'⟩ := L.comparator_eq_some hc'
  have h1 := c.h
  have h2 := c'.h
  rw [Fin.lt_def] at haa' h1 h2
  subst hci hci'
  rcases hov with h | h | h | h
  · exact absurd (congrArg Fin.val h) (by omega)
  · exact absurd (congrArg Fin.val h) (by omega)
  · have hs := L.symm _ _ hcj
    rw [h, hcj'] at hs
    exact absurd (congrArg Fin.val (Option.some.inj hs)) (by omega)
  · have hs := L.symm _ _ hcj
    have hs' := L.symm _ _ hcj'
    rw [h, hs'] at hs
    exact absurd (congrArg Fin.val (Option.some.inj hs)) (by omega)

/-- The empty layer. -/
def Layer.empty (n : ℕ) : Layer n where
  partner _ := none
  symm _ _ h := by simp at h
  irrefl _ := by simp

/-! **Layered networks** -/

/-- A network given as a list of layers. -/
structure Layered (n : ℕ) where
  layers : List (Layer n)

/-- The comparator network of a layered network: its layers in order. -/
def Layered.net (L : Layered n) : ComparatorNetwork n :=
  ⟨(L.layers.map Layer.comparators).flatten⟩

/-- A layered network's depth is at most its number of layers. -/
theorem Layered.depth_le (L : Layered n) : L.net.depth ≤ L.layers.length := by
  have h := depth_le_of_decomposition L.net (L.layers.map Layer.comparators)
    ⟨fun l hl ↦ by
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hl
      exact m.isParallel, rfl⟩
  simpa using h

/-- The partner of wire `w` in layer `τ`; `none` past the last layer. -/
def Layered.partner (L : Layered n) (τ : ℕ) (w : Fin n) : Option (Fin n) :=
  L.layers[τ]?.bind fun l ↦ l.partner w

/-- A partner as a number: `0` for none, `j + 1` for wire `j`. -/
def encodeWire : Option (Fin n) → ℕ
  | none => 0
  | some j => j.val + 1

/-! **Uniform families** -/

/-- The layered networks `N i` on `wires i` wires, for parameters `i` encoded as `enc i`, form a
    uniform family: `partnerProg` computes partners and `depthProg` the number of layers, both
    in cost `c (b + 1)^d`, where `b` is the bit length of the largest of the wire count and the
    program's inputs. The partner bound holds at every layer, past the last one too, where the
    partner is `none`: a union asks all its parts about the same layer. -/
structure Family {ι : Type*} (wires : ι → ℕ) (N : (i : ι) → Layered (wires i))
    (enc : ι → List ℕ) where
  partnerProg : Prog
  depthProg : Prog
  c : ℕ
  d : ℕ
  partner_eval : ∀ i (w : Fin (wires i)) τ,
    partnerProg.eval (enc i ++ [w.val, τ]) = encodeWire ((N i).partner τ w)
  depth_eval : ∀ i, depthProg.eval (enc i) = (N i).layers.length
  partner_cost : ∀ i (w : Fin (wires i)) τ,
    partnerProg.cost (enc i ++ [w.val, τ]) ≤ c * ((maxIn (wires i :: enc i ++ [w.val, τ])).size + 1) ^ d
  depth_cost : ∀ i, depthProg.cost (enc i) ≤ c * ((maxIn (wires i :: enc i)).size + 1) ^ d

end Uniform

end
