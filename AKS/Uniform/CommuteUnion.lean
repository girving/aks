module
/-
  # A Union Is Equivalent to Its Parts' Embedded Networks

  `Parts.union_equiv`: the union, listed layer by layer with each layer in wire order, is
  equivalent to listing the parts one after another, each part's network scatter-embedded. Each
  union layer is a reordering of the parts' layers, which are disjoint, and blocks of different
  parts commute (`CEquiv.transpose`).
-/

public import AKS.Uniform.CommuteNet
public import AKS.Uniform.Union
public import Mathlib.Data.List.Nodup
public import AKS.Uniform.Append

@[expose] public section

namespace Uniform

variable {n : ℕ}

theorem Comparator.ext' {c d : Comparator n} (hi : c.i = d.i) (hj : c.j = d.j) : c = d := by
  cases c; cases d; simp only at hi hj; subst hi hj; rfl

theorem Layer.mem_comparators_iff (L : Layer n) (c : Comparator n) :
    c ∈ L.comparators ↔ L.partner c.i = some c.j := by
  constructor
  · intro h
    obtain ⟨w, -, hw⟩ := List.mem_filterMap.mp h
    obtain ⟨hi, hj⟩ := L.comparator_eq_some hw
    rw [hi]; exact hj
  · intro h
    have := Layer.mem_comparators h c.h
    exact this

theorem Layer.nodup_comparators (L : Layer n) : L.comparators.Nodup :=
  (List.nodup_finRange n).filterMap fun _ _ _ ha ha' ↦
    (L.comparator_eq_some ha).1.symm.trans (L.comparator_eq_some ha').1

/-- Padding a list to `D` entries with empty blocks does not change its concatenation. -/
theorem flatMap_range_getD {α β : Type*} (f : α → List β) :
    ∀ (ls : List α) (D : ℕ), ls.length ≤ D →
      (List.range D).flatMap (fun τ ↦ (ls[τ]?.map f).getD []) = (ls.map f).flatten
  | [], D, _ => List.flatMap_eq_nil_iff.mpr fun _ _ ↦ by simp
  | l :: ls, D + 1, h => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.getElem?_cons_succ, List.map_cons, List.flatten_cons]
    rw [flatMap_range_getD f ls D (by simp at h; omega)]

namespace Parts

variable {size : ℕ → ℕ} (P : Parts n size) (L : (j : ℕ) → Layered (size j))

/-- A part's comparator placed in the union. -/
def embC (j : ℕ) (c : Comparator (size j)) : Comparator n :=
  { i := P.emb j c.i, j := P.emb j c.j, h := (P.emb j).lt_iff_lt.mpr c.h }

/-- Part `j`'s comparators at layer `τ`, placed in the union; empty past the last part. -/
def block (j τ : ℕ) : List (Comparator n) :=
  if j < P.count then (((L j).layers[τ]?).map fun l ↦ l.comparators.map (P.embC j)).getD [] else []

theorem part_eq {j j' : ℕ} (hj : j < P.count) (hj' : j' < P.count) {a : Fin (size j)}
    {b : Fin (size j')} (h : P.emb j a = P.emb j' b) : j = j' := by
  have h1 := P.locate_emb j a hj
  rw [h, P.locate_emb j' b hj'] at h1
  exact (congrArg Sigma.fst (Option.some.inj h1)).symm

theorem mem_block {j τ : ℕ} {c : Comparator n} (h : c ∈ P.block L j τ) :
    j < P.count ∧ ∃ c₀ : Comparator (size j), (L j).partner τ c₀.i = some c₀.j ∧ P.embC j c₀ = c := by
  unfold block at h
  split at h
  · rename_i hj
    refine ⟨hj, ?_⟩
    cases hl : (L j).layers[τ]? with
    | none => simp [hl] at h
    | some l =>
      simp only [hl, Option.map_some, Option.getD_some, List.mem_map] at h
      obtain ⟨c₀, hc₀, rfl⟩ := h
      refine ⟨c₀, ?_, rfl⟩
      simp only [Layered.partner, hl, Option.bind_some]
      exact (l.mem_comparators_iff c₀).mp hc₀
  · simp at h

theorem block_disjoint {p p' t t' : ℕ} (hp : p ≠ p') {c d : Comparator n} (hc : c ∈ P.block L p t)
    (hd : d ∈ P.block L p' t') : ¬c.overlaps d := by
  obtain ⟨hpc, c₀, -, rfl⟩ := P.mem_block L hc
  obtain ⟨hpc', d₀, -, rfl⟩ := P.mem_block L hd
  intro ho
  unfold Comparator.overlaps embC at ho
  rcases ho with ho | ho | ho | ho <;> exact hp (P.part_eq hpc hpc' ho)

theorem nodup_block (j τ : ℕ) : (P.block L j τ).Nodup := by
  unfold block
  split
  · cases hl : (L j).layers[τ]? with
    | none => simp
    | some l =>
      simp only [Option.map_some, Option.getD_some]
      refine l.nodup_comparators.map fun c d h ↦ ?_
      simp only [embC, Comparator.mk.injEq] at h
      exact Comparator.ext' ((P.emb j).injective h.1) ((P.emb j).injective h.2)
  · simp

theorem layer_equiv (τ : ℕ) :
    CEquiv (P.layer L τ).comparators ((List.range P.count).flatMap fun j ↦ P.block L j τ) := by
  refine CEquiv.of_perm ?_ (Layer.isParallel _)
  refine (List.perm_ext_iff_of_nodup (Layer.nodup_comparators _) ?_).mpr ?_
  · refine List.nodup_flatMap.mpr ⟨fun j _ ↦ P.nodup_block L j τ, ?_⟩
    refine (List.nodup_range).pairwise_of_forall_ne fun j _ j' _ hne c hc hc' ↦ ?_
    obtain ⟨hpc, c₀, -, rfl⟩ := P.mem_block L hc
    obtain ⟨hpc', c₁, -, h⟩ := P.mem_block L hc'
    simp only [embC, Comparator.mk.injEq] at h
    exact hne (P.part_eq hpc' hpc h.1).symm
  · intro c
    rw [Layer.mem_comparators_iff, List.mem_flatMap]
    show P.partner L τ c.i = some c.j ↔ _
    constructor
    · intro h
      cases hl : P.locate c.i with
      | none => rw [P.partner_of_locate_none L hl] at h; simp at h
      | some x =>
        obtain ⟨j, a⟩ := x
        obtain ⟨hj, hja⟩ := P.emb_locate c.i j a hl
        rw [← hja, P.partner_emb L hj] at h
        obtain ⟨b, hb, hbc⟩ := Option.map_eq_some_iff.mp h
        have hab : a < b := by
          have := c.h
          rw [← hja, ← hbc] at this
          exact (P.emb j).lt_iff_lt.mp this
        refine ⟨j, List.mem_range.mpr hj, ?_⟩
        simp only [block, hj, ite_true]
        unfold Layered.partner at hb
        cases hl' : (L j).layers[τ]? with
        | none => rw [hl'] at hb; simp at hb
        | some l =>
          rw [hl', Option.bind_some] at hb
          simp only [Option.map_some, Option.getD_some, List.mem_map]
          exact ⟨⟨a, b, hab⟩, (l.mem_comparators_iff _).mpr hb, Comparator.ext' hja hbc⟩
    · rintro ⟨j, -, hc⟩
      obtain ⟨hj, c₀, hc₀, rfl⟩ := P.mem_block L hc
      show P.partner L τ (P.emb j c₀.i) = some (P.emb j c₀.j)
      rw [P.partner_emb L hj, hc₀]
      rfl

/-- The union is equivalent to its parts' networks, scatter-embedded one after another. -/
theorem union_equiv (D : ℕ) (hD : ∀ j < P.count, (L j).layers.length ≤ D) :
    NetEquiv (P.union L D).net
      ⟨(List.range P.count).flatMap fun j ↦ ((L j).net.scatterEmbed n (P.emb j)).comparators⟩ := by
  have h1 : CEquiv (P.union L D).net.comparators
      ((List.range D).flatMap fun τ ↦ (List.range P.count).flatMap fun j ↦ P.block L j τ) := by
    simp only [Layered.net, Parts.union, List.map_map, List.flatMap_def]
    refine CEquiv.flatten ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun τ _ ↦ P.layer_equiv L τ
  have h2 := (CEquiv.transpose D (P.block L) (fun _ _ _ _ hp _ hc _ hd ↦
    P.block_disjoint L hp hc hd) P.count).symm
  refine CEquiv.trans h1 (CEquiv.trans h2 ?_)
  have : ∀ j ∈ List.range P.count, (List.range D).flatMap (P.block L j) =
      ((L j).net.scatterEmbed n (P.emb j)).comparators := by
    intro j hj
    have hj := List.mem_range.mp hj
    have hb : P.block L j = fun τ ↦
        (((L j).layers[τ]?).map fun l ↦ l.comparators.map (P.embC j)).getD [] :=
      funext fun τ ↦ by simp [block, hj]
    rw [hb, flatMap_range_getD _ _ D (hD j hj)]
    simp only [Layered.net, ComparatorNetwork.scatterEmbed, List.map_flatten, List.map_map]
    rfl
  rw [List.flatMap_congr this]
  exact CEquiv.refl _

/-- If each part's layered network is equivalent to a network `M j`, the union is equivalent to
    the `M j` scatter-embedded one after another. -/
theorem union_equiv_of (D : ℕ) (hD : ∀ j < P.count, (L j).layers.length ≤ D)
    (M : (j : ℕ) → ComparatorNetwork (size j)) (hM : ∀ j < P.count, NetEquiv (L j).net (M j)) :
    NetEquiv (P.union L D).net
      ⟨(List.range P.count).flatMap fun j ↦ ((M j).scatterEmbed n (P.emb j)).comparators⟩ := by
  refine NetEquiv.trans (P.union_equiv L D hD) ?_
  show CEquiv _ _
  simp only [List.flatMap_def]
  refine CEquiv.flatten ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun j hj ↦ (hM j (List.mem_range.mp hj)).scatterEmbed (P.emb j)

end Parts

theorem Layered.net_append {m : ℕ} (L₁ L₂ : Layered m) :
    (L₁.append L₂).net = ⟨L₁.net.comparators ++ L₂.net.comparators⟩ := by
  simp [Layered.net, Layered.append, List.map_append, List.flatten_append]

/-- Sequential composition of networks equivalent to `M₁` and `M₂` is equivalent to `M₁ ++ M₂`. -/
theorem Layered.append_equiv {m : ℕ} {L₁ L₂ : Layered m} {M₁ M₂ : ComparatorNetwork m}
    (h₁ : NetEquiv L₁.net M₁) (h₂ : NetEquiv L₂.net M₂) :
    NetEquiv (L₁.append L₂).net ⟨M₁.comparators ++ M₂.comparators⟩ := by
  rw [Layered.net_append]
  exact CEquiv.append h₁ h₂

end Uniform

end
