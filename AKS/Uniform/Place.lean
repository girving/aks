module
/-
  # Placing a Layered Network

  `untangle` (`AKS/Sort/Untangle.lean`) moves the wires of a network by an injective map and
  turns comparators that point the wrong way. Its placement is the network run on the placement
  itself, read as values (`untangle_snd`): after a comparator the smaller label sits at the
  smaller wire. So untangling a layer places each comparator by the current placement
  (`untangle_parallel`), and untangling respects commuting comparators (`untangle_cequiv`).

  `Layered.place` places each layer of a layered network by the placement the earlier layers
  leave; `Layered.place_equiv` shows it is `untangle` up to commuting comparators.
-/

public import AKS.Sort.Untangle
public import AKS.Uniform.Commute
public import AKS.Uniform.Exec
public import AKS.Uniform.Layered

@[expose] public section

namespace Uniform

variable {m n : ℕ}

/-- `untangle`'s placement is the network run on the placement. -/
theorem untangle_snd (f : Fin m → Fin n) (cs : List (Comparator m)) :
    (untangle f cs).2 = (⟨cs⟩ : ComparatorNetwork m).exec f := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    have e : (⟨c :: cs⟩ : ComparatorNetwork m).exec f =
        (⟨cs⟩ : ComparatorNetwork m).exec (c.apply f) := rfl
    rw [e, untangle.eq_2]
    split_ifs with h h'
    · rw [ih]
      congr 1
      funext k
      simp only [Comparator.apply]
      split_ifs with h1 h2
      · subst h1; exact (min_eq_left h.le).symm
      · subst h2; exact (max_eq_right h.le).symm
      · rfl
    · rw [ih]
      congr 1
      funext k
      simp only [Comparator.apply, Function.comp]
      split_ifs with h1 h2
      · subst h1; rw [Equiv.swap_apply_left]; exact (min_eq_right h'.le).symm
      · subst h2; rw [Equiv.swap_apply_right]; exact (max_eq_left h'.le).symm
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rw [ih]
      have e : f c.i = f c.j := le_antisymm (not_lt.mp h') (not_lt.mp h)
      congr 1
      funext k
      simp only [Comparator.apply]
      split_ifs with h1 h2
      · subst h1; rw [e, min_self]
      · subst h2; rw [e, max_self]
      · rfl

theorem untangle_append (f : Fin m → Fin n) (cs ds : List (Comparator m)) :
    untangle f (cs ++ ds) = ((untangle f cs).1 ++ (untangle (untangle f cs).2 ds).1,
      (untangle (untangle f cs).2 ds).2) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append, untangle.eq_2, untangle.eq_2]
    split_ifs <;> simp [ih]

theorem untangle_injective {f : Fin m → Fin n} (hf : Function.Injective f)
    (cs : List (Comparator m)) : Function.Injective (untangle f cs).2 := by
  induction cs generalizing f with
  | nil => exact hf
  | cons c cs ih =>
    rw [untangle.eq_2]
    split_ifs
    · exact ih hf
    · exact ih (hf.comp (Equiv.swap c.i c.j).injective)
    · exact ih hf

/-- A comparator placed by `g`, turned to point the right way. -/
def _root_.Comparator.placeBy (g : Fin m → Fin n) (c : Comparator m) : Option (Comparator n) :=
  if h : g c.i < g c.j then some ⟨g c.i, g c.j, h⟩
  else if h : g c.j < g c.i then some ⟨g c.j, g c.i, h⟩ else none

theorem _root_.Comparator.placeBy_congr {g g' : Fin m → Fin n} {c : Comparator m} (hi : g' c.i = g c.i)
    (hj : g' c.j = g c.j) : c.placeBy g' = c.placeBy g := by
  unfold Comparator.placeBy
  simp only [hi, hj]

theorem not_overlaps_iff {c d : Comparator m} :
    ¬c.overlaps d ↔ c.i ≠ d.i ∧ c.i ≠ d.j ∧ c.j ≠ d.i ∧ c.j ≠ d.j := by
  unfold Comparator.overlaps
  simp only [not_or]

/-- Untangling a layer places each comparator by the placement it starts with. -/
theorem untangle_parallel (g : Fin m → Fin n) : ∀ {cs : List (Comparator m)}, IsParallelLayer cs →
    (untangle g cs).1 = cs.filterMap (Comparator.placeBy g)
  | [], _ => rfl
  | c :: cs, hp => by
    have hc := (List.pairwise_cons.mp hp).1
    have hp' : IsParallelLayer cs := (List.pairwise_cons.mp hp).2
    rw [untangle.eq_2, List.filterMap_cons]
    split_ifs with h h'
    · simp only [Comparator.placeBy, h, ↓reduceDIte, untangle_parallel g hp']
    · have e : cs.filterMap (Comparator.placeBy (g ∘ Equiv.swap c.i c.j)) =
          cs.filterMap (Comparator.placeBy g) := by
        refine List.filterMap_congr rfl fun d hd ↦ ?_
        obtain ⟨a1, a2, a3, a4⟩ := not_overlaps_iff.mp (hc d hd)
        exact Comparator.placeBy_congr
          (by simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne a1.symm a3.symm])
          (by simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne a2.symm a4.symm])
      have hn : ¬g c.i < g c.j := h
      simp only [Comparator.placeBy, hn, h', ↓reduceDIte, untangle_parallel _ hp', e]
    · have hn : ¬g c.i < g c.j := h
      simp only [Comparator.placeBy, hn, h', ↓reduceDIte, untangle_parallel g hp']

theorem placeBy_disjoint {g : Fin m → Fin n} (hg : Function.Injective g) {c c' : Comparator m}
    {d d' : Comparator n} (hd : c.placeBy g = some d) (hd' : c'.placeBy g = some d')
    (h : ¬c.overlaps c') : ¬d.overlaps d' := by
  have mem : ∀ {c : Comparator m} {d : Comparator n}, c.placeBy g = some d →
      (d.i = g c.i ∧ d.j = g c.j) ∨ (d.i = g c.j ∧ d.j = g c.i) := by
    intro c d hd
    unfold Comparator.placeBy at hd
    split_ifs at hd <;> simp only [Option.some.injEq] at hd <;> subst hd <;> simp
  obtain ⟨a1, a2, a3, a4⟩ := not_overlaps_iff.mp h
  rw [not_overlaps_iff]
  rcases mem hd with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases mem hd' with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    simp only [e1, e2, e3, e4, ne_eq, hg.eq_iff] <;> tauto

/-- Untangling respects commuting comparators. -/
theorem untangle_cequiv {g : Fin m → Fin n} (hg : Function.Injective g) {a b : List (Comparator m)}
    (h : CEquiv a b) : CEquiv (untangle g a).1 (untangle g b).1 := by
  induction h with
  | refl => exact CEquiv.refl _
  | trans _ _ ih ih' => exact ih.trans ih'
  | swap l₁ l₂ c c' h =>
    have two : ∀ (x y : Comparator m), x :: y :: l₂ = [x, y] ++ l₂ := fun _ _ ↦ rfl
    set g₁ := (untangle g l₁).2
    have hg₁ : Function.Injective g₁ := untangle_injective hg l₁
    have ex : (untangle g₁ [c, c']).2 = (untangle g₁ [c', c]).2 := by
      rw [untangle_snd, untangle_snd]
      exact NetEquiv.exec_eq (a := ⟨[c, c']⟩) (b := ⟨[c', c]⟩) (CEquiv.swap [] [] c c' h) g₁
    have p1 : IsParallelLayer [c, c'] := by simp [IsParallelLayer, h]
    have p2 : IsParallelLayer [c', c] := by simp [IsParallelLayer, not_overlaps_comm h]
    rw [untangle_append, untangle_append, two, two, untangle_append, untangle_append, ex,
      untangle_parallel _ p1, untangle_parallel _ p2]
    refine CEquiv.append_left _ (CEquiv.append_right _ ?_)
    exact CEquiv.filterMap _ (fun _ _ _ _ hd hd' hov ↦ placeBy_disjoint hg₁ hd hd' hov)
      (CEquiv.swap [] [] c c' h)

/-! **Placing layers** -/

/-- The wire `g` sends to `r`, if any. -/
def invFind (g : Fin m → Fin n) (r : Fin n) : Option (Fin m) :=
  (List.finRange m).find? fun u ↦ g u = r

theorem invFind_eq_some {g : Fin m → Fin n} (hg : Function.Injective g) {r : Fin n} {u : Fin m} :
    invFind g r = some u ↔ g u = r := by
  unfold invFind
  constructor
  · intro h
    simpa using List.find?_some h
  · intro h
    obtain ⟨w, hw⟩ : ∃ w, (List.finRange m).find? (fun u ↦ decide (g u = r)) = some w :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨u, List.mem_finRange u, by simp [h]⟩)
    have e : g w = r := by simpa using List.find?_some hw
    rw [hw, hg (e.trans h.symm)]

theorem Layer.mem_comparators_iff_partner {L : Layer n} {c : Comparator n} :
    c ∈ L.comparators ↔ L.partner c.i = some c.j := by
  refine ⟨fun h ↦ ?_, fun h ↦ L.mem_comparators h c.h⟩
  unfold Layer.comparators at h
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
  obtain ⟨e, hp⟩ := L.comparator_eq_some ha
  rw [e]
  exact hp

/-- A layer with its wires placed by `g`. -/
def Layer.place (L : Layer m) (g : Fin m → Fin n) (hg : Function.Injective g) : Layer n where
  partner r := (invFind g r).bind fun u ↦ (L.partner u).map g
  symm r p h := by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [(invFind_eq_some hg).mpr rfl]
    simp only [Option.bind_some, L.symm _ _ hv, Option.map_some, (invFind_eq_some hg).mp hu]
  irrefl r h := by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp h
    rw [← (invFind_eq_some hg).mp hu] at e
    exact L.irrefl u (hg e ▸ hv)

theorem Layer.place_partner {L : Layer m} {g : Fin m → Fin n} (hg : Function.Injective g) (u : Fin m) :
    (L.place g hg).partner (g u) = (L.partner u).map g := by
  simp only [Layer.place, (invFind_eq_some hg).mpr rfl, Option.bind_some]

theorem Layer.apply_injective {L : Layer m} {g : Fin m → Fin n} (hg : Function.Injective g) :
    Function.Injective (L.apply g) := by
  rw [← Layer.exec_comparators, ← untangle_snd]
  exact untangle_injective hg _

theorem parallel_filterMap_placeBy {g : Fin m → Fin n} (hg : Function.Injective g)
    {cs : List (Comparator m)} (hp : IsParallelLayer cs) :
    IsParallelLayer (cs.filterMap (Comparator.placeBy g)) :=
  hp.filterMap _ fun _ _ h _ hd _ hd' ↦ placeBy_disjoint hg hd hd' h

theorem Comparator.ext_ij {c d : Comparator n} (hi : c.i = d.i) (hj : c.j = d.j) : c = d := by
  cases c; cases d; simp only at hi hj; subst hi hj; rfl

/-- A placed layer is its untangled comparators, up to order. -/
theorem Layer.place_equiv (L : Layer m) {g : Fin m → Fin n} (hg : Function.Injective g) :
    CEquiv (L.place g hg).comparators (untangle g L.comparators).1 := by
  rw [untangle_parallel g L.isParallel]
  have np := (L.place g hg).isParallel
  have nq := parallel_filterMap_placeBy hg L.isParallel
  refine CEquiv.of_perm ((List.perm_ext_iff_of_nodup ?_ ?_).mpr fun d ↦ ?_) np
  · exact np.imp fun h e ↦ by subst e; exact h (Or.inl rfl)
  · exact nq.imp fun h e ↦ by subst e; exact h (Or.inl rfl)
  rw [Layer.mem_comparators_iff_partner, List.mem_filterMap]
  constructor
  · intro h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp h
    have eu := (invFind_eq_some hg).mp hu
    rcases lt_or_gt_of_ne (fun h : u = v ↦ L.irrefl u (h ▸ hv)) with uv | vu
    · refine ⟨⟨u, v, uv⟩, Layer.mem_comparators_iff_partner.mpr hv, ?_⟩
      have lt : g u < g v := by rw [eu, e]; exact d.h
      simp only [Comparator.placeBy, lt, ↓reduceDIte, Option.some.injEq]
      exact Comparator.ext_ij eu e
    · refine ⟨⟨v, u, vu⟩, Layer.mem_comparators_iff_partner.mpr (L.symm _ _ hv), ?_⟩
      have lt : g u < g v := by rw [eu, e]; exact d.h
      simp only [Comparator.placeBy, not_lt.mpr lt.le, lt, ↓reduceDIte, Option.some.injEq]
      exact Comparator.ext_ij eu e
  · rintro ⟨c, hc, hd⟩
    have hp := Layer.mem_comparators_iff_partner.mp hc
    unfold Comparator.placeBy at hd
    split_ifs at hd <;> simp only [Option.some.injEq] at hd <;> subst hd
    · simp only [Layer.place_partner, hp, Option.map_some]
    · simp only [Layer.place_partner, L.symm _ _ hp, Option.map_some]

/-- Place each layer by the placement the earlier layers leave. -/
def placeLayers : List (Layer m) → (g : Fin m → Fin n) → Function.Injective g → List (Layer n)
  | [], _, _ => []
  | L :: Ls, g, hg => L.place g hg :: placeLayers Ls (L.apply g) (Layer.apply_injective hg)

/-- A layered network with its wires placed by `f`. -/
def Layered.place (L : Layered m) (f : Fin m → Fin n) (hf : Function.Injective f) : Layered n :=
  ⟨placeLayers L.layers f hf⟩

theorem placeLayers_equiv : ∀ (Ls : List (Layer m)) (g : Fin m → Fin n) (hg : Function.Injective g),
    CEquiv ((placeLayers Ls g hg).map Layer.comparators).flatten
      (untangle g (Ls.map Layer.comparators).flatten).1
  | [], _, _ => CEquiv.refl _
  | L :: Ls, g, hg => by
    simp only [placeLayers, List.map_cons, List.flatten_cons]
    rw [untangle_append, untangle_snd, Layer.exec_comparators]
    exact (L.place_equiv hg).append (placeLayers_equiv Ls _ _)

/-- Placing a layered network layer by layer is `untangle`, up to commuting comparators. -/
theorem Layered.place_equiv (L : Layered m) {f : Fin m → Fin n} (hf : Function.Injective f) :
    NetEquiv (L.place f hf).net ⟨(untangle f L.net.comparators).1⟩ :=
  placeLayers_equiv L.layers f hf

end Uniform

end
