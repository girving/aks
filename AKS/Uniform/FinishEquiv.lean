module
/-
  # The Finishing Sort's Equivalence to `finishAt`

  `FinishTiles pl`: every subtree rooted at level `k − 3` holds exactly the wires `w` with
  `w / 8` its index, i.e. the wires `[8x, 8x + 8)`. This is the final placement's interval
  structure at `seiferasParams` (nothing is left above level `k − 3`; checked in Rust,
  `rust/bag-subtree.rs`, for `k = 10 … 20`), taken here as a hypothesis.

  `finishLayered_equiv`: under `FinishTiles pl` and `3 ≤ k`, the uniform finishing sort
  `finishLayered k` (`AKS/Uniform/Finish.lean`) is `(finishAt p pl).net` up to swapping
  comparators on disjoint wires.
-/

public import AKS.Uniform.Finish
public import AKS.Uniform.CommuteUnion
public import AKS.Bags.Network

@[expose] public section

namespace Uniform

/-- The level-`(k − 3)` subtrees of `pl` tile the wires in order, `8` each: subtree `x` holds
    the wires `[8x, 8x + 8)`. -/
def FinishTiles {k : ℕ} (pl : Placement k) : Prop :=
  ∀ b : Bag k, b.l = k - 3 → ∀ w : Fin (2 ^ k), w ∈ subregs pl b ↔ w.val / 8 = b.x

/-- Scatter-embedding a network on a register set with the set's own order embedding is
    scatter-embedding along any order embedding onto that set. -/
theorem scatterEmbed_orderEmbOfFin {m n : ℕ} (net : (c : ℕ) → ComparatorNetwork c)
    (e : Fin m ↪o Fin n) (s : Finset (Fin n)) (hs : ∀ w, w ∈ s ↔ ∃ a, e a = w) :
    (net s.card).scatterEmbed n (s.orderEmbOfFin rfl) = (net m).scatterEmbed n e := by
  have hse : s = Finset.univ.map e.toEmbedding := by
    ext w
    rw [hs]
    simp
  have hc : s.card = m := by rw [hse, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  suffices ∀ c (h : s.card = c), (net c).scatterEmbed n (s.orderEmbOfFin h) =
      (net m).scatterEmbed n e from this _ rfl
  intro c h
  obtain rfl : c = m := h.symm.trans hc
  rw [← Finset.orderEmbOfFin_unique' h fun a ↦ (hs _).mpr ⟨a, rfl⟩]

/-- The bag at level `k − 3` with index `x`. -/
def finishBag (k x : ℕ) (hx : x < 2 ^ (k - 3)) : Bag k := ⟨k - 3, x, by omega, hx⟩

theorem finishAt_net (p : Params) {k : ℕ} (pl : Placement k) :
    (finishAt p pl).net = ⟨(List.range (2 ^ (k - 3))).attach.flatMap fun x ↦
      (let regs := subregs pl (finishBag k x.1 (List.mem_range.mp x.2))
       (bitonicNetwork regs.card).scatterEmbed (2 ^ k) (regs.orderEmbOfFin rfl)).comparators⟩ := by
  simp only [finishAt, Build.emit, bagsAt, List.flatMap_map]
  rfl

/-- Subtree `x`'s registers, under `FinishTiles`, are block `x` of the finishing sort. -/
theorem subregs_finishBag {k : ℕ} (hk : 3 ≤ k) {pl : Placement k} (h : FinishTiles pl) (x : ℕ)
    (hx : x < 2 ^ (k - 3)) (w : Fin (2 ^ k)) :
    w ∈ subregs pl (finishBag k x hx) ↔ ∃ a, finishEmb k x a = w := by
  rw [h _ rfl]
  have h8 := finS_eq k hk
  constructor
  · intro hw
    refine ⟨⟨w.val % 8, by rw [h8]; exact Nat.mod_lt _ (by norm_num)⟩, Fin.ext ?_⟩
    rw [finishEmb_val, Nat.mod_eq_of_lt hx]
    show finS k * x + w.val % 8 = w.val
    have hw' : w.val / 8 = x := hw
    rw [h8, ← hw']
    exact Nat.div_add_mod _ _
  · rintro ⟨⟨v, hv⟩, rfl⟩
    rw [finishEmb_val, Nat.mod_eq_of_lt hx]
    show (finS k * x + v) / 8 = x
    rw [h8] at hv ⊢
    omega

/-- The uniform finishing sort is `finishAt`, up to swapping comparators on disjoint wires,
    whenever the level-`(k − 3)` subtrees tile the wires. -/
theorem finishLayered_equiv (p : Params) {k : ℕ} (hk : 3 ≤ k) (pl : Placement k)
    (h : FinishTiles pl) : NetEquiv (finishLayered k).net (finishAt p pl).net := by
  have hu := (finishParts k).union_equiv_of
    (fun _ ↦ (bitonicLayered (Nat.clog 2 (finS k))).restrict (finS k) (bitonic_le_wires _)) 6
    (fun _ _ ↦ finish_length_le k _ rfl) (fun _ ↦ bitonicNetwork (finS k))
    (fun _ _ ↦ bitonicUniform_equiv _)
  have heq : (⟨(List.range (finishParts k).count).flatMap fun j ↦
      ((bitonicNetwork (finS k)).scatterEmbed (2 ^ k) ((finishParts k).emb j)).comparators⟩ :
        ComparatorNetwork (2 ^ k)) = (finishAt p pl).net := by
    rw [finishAt_net, finishParts_count]
    congr 1
    conv_lhs => rw [← List.attach_map_subtype_val (List.range (2 ^ (k - 3))), List.flatMap_map]
    refine List.flatMap_congr fun x _ ↦ ?_
    show _ = ((bitonicNetwork (subregs pl (finishBag k x.1 _)).card).scatterEmbed _ _).comparators
    rw [scatterEmbed_orderEmbOfFin bitonicNetwork (finishEmb k x.1) _
      (subregs_finishBag hk h x.1 (List.mem_range.mp x.2))]
    rfl
  rw [← heq]
  exact hu

/-- At `seiferasParams`, after the last stage. -/
theorem finishLayered_equiv_seiferas {k : ℕ} (hk : 3 ≤ k)
    (h : FinishTiles (stages seiferasParams k (numStages seiferasParams k)).value) :
    NetEquiv (finishLayered k).net
      (finishAt seiferasParams (stages seiferasParams k (numStages seiferasParams k)).value).net :=
  finishLayered_equiv _ hk _ h

end Uniform

end
