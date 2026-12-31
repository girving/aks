module
/-
  # One Stage of the Bag Tree: the Union Equals the Stage

  `stageParts_union_equiv`: running, on every bag's part (`stageParts`), a network equivalent to
  that bag's separator gives the comparators of stage `t` (`stage seiferasParams (pl k t) t`) up
  to swapping comparators on disjoint wires. The union lists the bags by part number, the stage
  by `allBags`; the two orders are permutations of one another and different bags' comparators
  use disjoint wires (`CEquiv.flatten_perm`).

  `selOf k t j`: part `j`'s inputs `[m, a, b]` to the separator family `sepAllFamily`, with
  `m = ⌊s / 2⌋` and `a / b = effectiveGamma γ cap (2m)` (`γ · cap = capNum / (202 capDen)`), and
  `sel_equiv`: that family's network is part `j`'s separator.
-/

public import AKS.Uniform.BagStageParts
public import AKS.Uniform.SepAll
public import AKS.Uniform.BagTables
public import AKS.Bags.Depth

@[expose] public section

namespace Uniform

namespace BagStage

open Finset

/-- The effective separator fraction of part `j`'s bag in stage `t` (as in `stage`). -/
def γe (k t j : ℕ) : ℚ :=
  effectiveGamma seiferasParams.γ (capacity seiferasParams k t (bagOf k j).l) (2 * half k t j)

/-- Part `j`'s separator in stage `t`. -/
def sepOf (k t j : ℕ) : ComparatorNetwork (2 * half k t j) := LPS.sepCfg.net (γe k t j) (half k t j)

/-- A bag's separator in stage `t`, scatter-embedded, as `stage` emits it. -/
def bagComps (k t : ℕ) (b : Bag k) : List (Comparator (2 ^ k)) :=
  ((LPS.sepCfg.net (effectiveGamma seiferasParams.γ (capacity seiferasParams k t b.l)
    (2 * (((pl k t).regs b).card / 2))) (((pl k t).regs b).card / 2)).scatterEmbed (2 ^ k)
      (sepEmb ((pl k t).regs b))).comparators

theorem stage_comparators (k t : ℕ) :
    (_root_.stage seiferasParams (pl k t) t).net.comparators = ((allBags k).map (bagComps k t)).flatten := by
  simp only [Build.net_bind, Build.net_emit, Build.net_pure, List.append_nil,
    _root_.stage, separateAndSplit, separate, List.flatMap_def]
  rfl

theorem bagComps_wire {k t : ℕ} {b : Bag k} {c : Comparator (2 ^ k)} (hc : c ∈ bagComps k t b) :
    c.i ∈ (pl k t).regs b ∧ c.j ∈ (pl k t).regs b := by
  obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ := scatterEmbed_wire_mem _ _ c hc
  exact ⟨ha ▸ sepEmb_mem _ a, ha' ▸ sepEmb_mem _ a'⟩

theorem bagComps_disjoint {k t : ℕ} {b b' : Bag k} (hb : b ≠ b') :
    ∀ c ∈ bagComps k t b, ∀ d ∈ bagComps k t b', ¬c.overlaps d := by
  intro c hc d hd ho
  have h := disjoint_left.mp ((pl k t).disjoint b b' hb)
  obtain ⟨c1, c2⟩ := bagComps_wire hc
  obtain ⟨d1, d2⟩ := bagComps_wire hd
  unfold Comparator.overlaps at ho
  rcases ho with e | e | e | e
  · exact h c1 (e ▸ d1)
  · exact h c1 (e ▸ d2)
  · exact h c2 (e ▸ d1)
  · exact h c2 (e ▸ d2)

theorem bags_perm (k : ℕ) : ((List.range (count k)).map (bagOf k)).Perm (allBags k) := by
  have h1 : ((List.range (count k)).map (bagOf k)).Nodup :=
    List.Nodup.map_on (fun x hx y hy e ↦ by
      rw [← bagIdx_bagOf (List.mem_range.mp hx), e, bagIdx_bagOf (List.mem_range.mp hy)])
      List.nodup_range
  refine (List.perm_ext_iff_of_nodup h1 allBags_nodup).mpr fun b ↦
    ⟨fun _ ↦ Bag.mem_allBags b, fun _ ↦ List.mem_map.mpr ⟨bagIdx b, ?_, bagOf_bagIdx b⟩⟩
  exact List.mem_range.mpr (bagIdx_lt b)

/-- A union over the bags of networks equivalent to their separators is stage `t`. -/
theorem stageParts_union_equiv (k t D : ℕ) (L : (j : ℕ) → Layered (2 * half k t j))
    (hD : ∀ j < count k, (L j).layers.length ≤ D)
    (hM : ∀ j < count k, NetEquiv (L j).net (sepOf k t j)) :
    NetEquiv ((stageParts k t).union L D).net (_root_.stage seiferasParams (pl k t) t).net := by
  refine ((stageParts k t).union_equiv_of L D hD (sepOf k t) hM).trans ?_
  show CEquiv _ (_root_.stage seiferasParams (pl k t) t).net.comparators
  rw [stage_comparators]
  have e : ((List.range (stageParts k t).count).flatMap fun j ↦
      ((sepOf k t j).scatterEmbed (2 ^ k) ((stageParts k t).emb j)).comparators) =
      (((List.range (count k)).map (bagOf k)).map (bagComps k t)).flatten := by
    rw [List.flatMap_def, List.map_map]; rfl
  rw [e]
  refine CEquiv.flatten_perm ((bags_perm k).map _) ?_
  rw [List.pairwise_map]
  have h1 : ((List.range (count k)).map (bagOf k)).Nodup :=
    List.Nodup.map_on (fun x hx y hy e ↦ by
      rw [← bagIdx_bagOf (List.mem_range.mp hx), e, bagIdx_bagOf (List.mem_range.mp hy)])
      List.nodup_range
  exact h1.pairwise_of_forall_ne fun b _ b' _ hb ↦ bagComps_disjoint hb

/-! **The separators' inputs** -/

/-- Part `j`'s inputs `[m, a, b]` to `sepAllFamily` in stage `t`. -/
def selOf (k t j : ℕ) : SelIdx :=
  ⟨half k t j, capNum k t (bagOf k j).l, 202 * capDen t (bagOf k j).l * (2 * half k t j)⟩

theorem γe_eq {k t j : ℕ} (hm : 0 < half k t j) :
    γe k t j = ((selOf k t j).a : ℚ) / (selOf k t j).b := by
  unfold γe effectiveGamma selOf
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)), capacity_seiferas,
    show seiferasParams.γ = 1 / 202 from rfl]
  have := capDen_pos t (bagOf k j).l
  have h1 : (0 : ℚ) < capDen t (bagOf k j).l := by exact_mod_cast this
  have h2 : (0 : ℚ) < half k t j := by exact_mod_cast hm
  push_cast
  field_simp

theorem sel_equiv (k t j : ℕ) :
    NetEquiv (sepAllLayered LPS.sepCfg (selOf k t j)).net (sepOf k t j) := by
  refine sepAllFamily_equiv LPS.sepCfg (selOf k t j) fun hm ↦ ?_
  have hm0 : 0 < half k t j := by
    have := LPS.sepCfg.H_pos; have := LPS.sepCfg.hX₀
    exact lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hm
  exact ⟨Nat.mul_pos (Nat.mul_pos (by norm_num) (capDen_pos _ _)) (by omega), γe_eq hm0⟩

end BagStage

end Uniform

end
