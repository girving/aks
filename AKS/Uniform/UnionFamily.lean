module
/-
  # Unions as Uniform Families

  `UnionSpec`: parts of a union that are instances of a uniform family, with small programs that
  locate a wire's part and position, give a part's parameters and embed a part's wire back, each
  costing at most `c (b + 1)^d` on every input. `UnionSpec.partner_eval`: the union's partner
  program computes the union's partners. `UnionCost.lean` bounds its cost and builds the family.
-/

public import AKS.Uniform.UnionProg
public import AKS.Uniform.Union
public import Mathlib.Data.Fin.Pigeonhole
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Uniform

theorem size_maxIn_le {S : ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, x.size ≤ S) → (maxIn l).size ≤ S
  | [], _ => by simp [maxIn]
  | x :: l, h => by
    show (max x (maxIn l)).size ≤ S
    rcases le_total x (maxIn l) with hx | hx
    · rw [max_eq_right hx]; exact size_maxIn_le fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    · rw [max_eq_left hx]; exact h x (by simp)

theorem encodeWire_le {n : ℕ} : ∀ o : Option (Fin n), encodeWire o ≤ n
  | none => Nat.zero_le _
  | some j => j.isLt

theorem size_le_of_lt_pow {r m : ℕ} (h : r < m) : r.size ≤ m :=
  Nat.size_le.2 (h.trans (Nat.lt_two_pow_self))

theorem Layered.lt_of_partner_some {m : ℕ} {L : Layered m} {τ : ℕ} {a b : Fin m}
    (h : L.partner τ a = some b) : τ < L.layers.length := by
  by_contra hτ
  simp [Layered.partner, List.getElem?_eq_none (by omega : L.layers.length ≤ τ)] at h

theorem Parts.union_partner_eq {n : ℕ} {size : ℕ → ℕ} (P : Parts n size) (L : (j : ℕ) → Layered (size j))
    (D τ : ℕ) (w : Fin n) :
    (P.union L D).partner τ w = if τ < D then P.partner L τ w else none := by
  split
  · rename_i h; exact P.union_partner L h w
  · rename_i h
    simp only [Layered.partner, Parts.union, List.getElem?_map]
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem Parts.size_le {n : ℕ} {size : ℕ → ℕ} (P : Parts n size) (j : ℕ) : size j ≤ n :=
  Fin.le_of_embedding (P.emb j).toEmbedding

/-- Parts of each instance `i` of a union: part `j` is instance `q i j` of an inner family, with
    programs locating a wire's part (`partP`, `0` outside every part, else the part plus one) and
    position (`posP`), giving a part's parameters (`encP`), embedding a part's wire back (`embP`)
    and giving the union's number of layers (`depthP`). -/
structure UnionSpec {ι ι' : Type*} (wires : ι → ℕ) (enc : ι → List ℕ) (wires' : ι' → ℕ)
    (enc' : ι' → List ℕ) where
  q : ι → ℕ → ι'
  parts : (i : ι) → Parts (wires i) (fun j ↦ wires' (q i j))
  D : ι → ℕ
  k : ℕ
  k' : ℕ
  hk : ∀ i, (enc i).length = k
  hk' : ∀ i', (enc' i').length = k'
  partP : Prog
  posP : Prog
  encP : Prog
  embP : Prog
  depthP : Prog
  c : ℕ
  d : ℕ
  part_eval : ∀ i w, partP.eval (enc i ++ [w.val]) =
    match (parts i).locate w with
    | none => 0
    | some x => x.1 + 1
  pos_eval : ∀ i w x, (parts i).locate w = some x → posP.eval (enc i ++ [w.val]) = x.2.val
  enc_eval : ∀ i j, j < (parts i).count → ∀ r < k',
    encP.eval (enc i ++ [j, r]) = (enc' (q i j)).getD r 0
  emb_eval : ∀ i j (a : Fin (wires' (q i j))), j < (parts i).count →
    embP.eval (enc i ++ [j, a.val]) = ((parts i).emb j a).val
  depth_eval : ∀ i, depthP.eval (enc i) = D i
  cost_le : ∀ P ∈ [partP, posP, encP, embP, depthP], ∀ i xs,
    P.cost (enc i ++ xs) ≤ c * ((maxIn (wires i :: enc i ++ xs)).size + 1) ^ d

/-- The union's degree. -/
def unionD (d dF : ℕ) : ℕ := max d 1 * max d 1 * max dF 1

/-- The union's constant. -/
def unionC (c d cF dF k k' : ℕ) : ℕ :=
  2 * c + k' * (c * (c + k' + 1) ^ d + c + k + k' + 8) +
    cF * (1 + (c + k' + 1) + c * (c + k' + 1) ^ d) ^ dF + 2 * (c * (c + 1) ^ d) + 2 * (c + 1) +
    3 * k + k' + 31

theorem pow_le_of_le_mul {s C X e d : ℕ} (h : s ≤ C * X ^ e) : s ^ d ≤ C ^ d * X ^ (e * d) :=
  (Nat.pow_le_pow_left h d).trans_eq (by rw [mul_pow, ← pow_mul])

namespace UnionSpec

variable {ι ι' : Type*} {wires : ι → ℕ} {enc : ι → List ℕ} {wires' : ι' → ℕ} {enc' : ι' → List ℕ}
  {N' : (i' : ι') → Layered (wires' i')} (U : UnionSpec wires enc wires' enc')

/-- The union's network: every part runs its instance of the inner family. -/
def net (i : ι) : Layered (wires i) := (U.parts i).union (fun j ↦ N' (U.q i j)) (U.D i)

theorem enc_list (i : ι) {j : ℕ} (hj : j < (U.parts i).count) :
    (List.range U.k').map (fun r ↦ U.encP.eval (enc i ++ [j, r])) = enc' (U.q i j) := by
  apply List.ext_getElem (by simp [U.hk'])
  intro r h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [U.enc_eval i j hj r (by simpa using h1), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

theorem partner_eval (F : Family wires' N' enc')
    (hD : ∀ i j, j < (U.parts i).count → (N' (U.q i j)).layers.length ≤ U.D i)
    (i : ι) (w : Fin (wires i)) (τ : ℕ) :
    (unionPartner U.k U.k' U.partP U.posP U.embP U.encP F.partnerProg).eval (enc i ++ [w.val, τ]) =
      encodeWire ((U.net (N' := N') i).partner τ w) := by
  rw [unionPartner_eval _ _ _ _ _ _ _ _ (U.hk i), U.part_eval, net, Parts.union_partner_eq]
  cases hl : (U.parts i).locate w with
  | none => simp [Parts.partner, hl, encodeWire]
  | some x =>
    obtain ⟨j, a⟩ := x
    obtain ⟨hj, -⟩ := (U.parts i).emb_locate w j a hl
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, U.pos_eval i w _ hl,
      U.enc_list i hj, F.partner_eval (U.q i j) a τ]
    cases hp : (N' (U.q i j)).partner τ a with
    | none => simp [Parts.partner, hl, hp, encodeWire]
    | some b =>
      have hτ : τ < U.D i := (Layered.lt_of_partner_some hp).trans_le (hD i j hj)
      simp [Parts.partner, hl, hp, encodeWire, hτ, U.emb_eval i j b hj]

end UnionSpec

end Uniform

end
