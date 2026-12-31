module
/-
  # Block Rounds as Unions

  A block round `blockRound net U` (`AKS/Halver/BlockNet.lean`) runs `net` on the blocks of
  `R * (q + 1)` wires: block `j` has the wire in column `U r j` of row `r`. `blockParts q R U`
  describes these blocks as `Parts`: wire `wire r u` lies in block `(U r).symm u` at position
  `r`. `blockParts_union_equiv`: the union of networks equivalent to `net` is equivalent to
  `blockRound net U`.
-/

public import AKS.Uniform.CommuteUnion
public import AKS.Halver.BlockNet

@[expose] public section

namespace Uniform

variable {q R : ℕ}

/-- Column `j mod (q + 1)`. -/
def blockCol (q j : ℕ) : Fin (q + 1) := ⟨j % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩

theorem blockCol_val (j : Fin (q + 1)) : blockCol q j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)

/-- The blocks of a block round as parts: block `j` has the wire in column `U r j` of row `r`. -/
def blockParts (q R : ℕ) (U : Fin R → Equiv.Perm (Fin (q + 1))) :
    Parts (R * (q + 1)) (fun _ ↦ R) where
  count := q + 1
  emb j := blockEmb fun r ↦ U r (blockCol q j)
  locate w := some (⟨((U (finProdFinEquiv.symm w).1).symm (finProdFinEquiv.symm w).2).val,
    (finProdFinEquiv.symm w).1⟩ : Σ _ : ℕ, Fin R)
  locate_emb j a hj := by
    simp only [blockEmb_apply, wire, Equiv.symm_apply_apply, blockCol, Nat.mod_eq_of_lt hj]
  emb_locate w j a h := by
    simp only [Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain rfl := eq_of_heq h2
    refine ⟨Fin.isLt _, ?_⟩
    show wire _ _ = w
    rw [blockCol_val]
    dsimp only
    rw [Equiv.apply_symm_apply, wire, Prod.mk.eta]
    exact finProdFinEquiv.apply_symm_apply w

theorem blockParts_locate (U : Fin R → Equiv.Perm (Fin (q + 1))) (w : Fin (R * (q + 1))) :
    (blockParts q R U).locate w = some ⟨((U w.divNat).symm w.modNat).val, w.divNat⟩ := rfl

theorem blockParts_emb_val (U : Fin R → Equiv.Perm (Fin (q + 1))) (j : ℕ) (a : Fin R) :
    ((blockParts q R U).emb j a).val = (U a (blockCol q j)).val + (q + 1) * a.val := rfl

/-- The blocks listed by number are the blocks of `blockRound`. -/
theorem blockParts_flatMap (U : Fin R → Equiv.Perm (Fin (q + 1))) (net : ComparatorNetwork R) :
    (⟨(List.range (blockParts q R U).count).flatMap fun j ↦
        (net.scatterEmbed (R * (q + 1)) ((blockParts q R U).emb j)).comparators⟩ :
      ComparatorNetwork (R * (q + 1))) = blockRound net U := by
  unfold blockRound
  congr 1
  show (List.range (q + 1)).flatMap _ = _
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun w _ ↦ ?_
  show (net.scatterEmbed _ (blockEmb fun r ↦ U r (blockCol q w.val))).comparators = _
  rw [blockCol_val]

/-- A union on the blocks of networks equivalent to `net` is equivalent to the block round. -/
theorem blockParts_union_equiv (U : Fin R → Equiv.Perm (Fin (q + 1))) (L : ℕ → Layered R)
    (D : ℕ) (hD : ∀ j < q + 1, (L j).layers.length ≤ D) (net : ComparatorNetwork R)
    (hL : ∀ j < q + 1, NetEquiv (L j).net net) :
    NetEquiv ((blockParts q R U).union L D).net (blockRound net U) := by
  rw [← blockParts_flatMap U net]
  exact (blockParts q R U).union_equiv_of L D hD (fun _ ↦ net) hL

end Uniform

end
