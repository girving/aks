module
/-
  # Executing Layers Pointwise

  A layer's comparators are pairwise disjoint, so executing them in any order gives
  `Layer.apply`: each wire takes the minimum or maximum of itself and its partner
  (`Layer.exec_comparators`). A layered network then executes as a fold of `Layer.apply` over
  its layers (`Layered.exec_net`). Combinators are proved correct against this pointwise
  semantics.
-/

public import AKS.Uniform.Layered

@[expose] public section

namespace Uniform

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- A comparator only changes its two wires. -/
theorem Comparator.apply_of_ne (c : Comparator n) (v : Fin n → α) {w : Fin n} (hi : w ≠ c.i)
    (hj : w ≠ c.j) : c.apply v w = v w := by
  simp [Comparator.apply, hi, hj]

/-- A comparator's output at its wires depends only on the input at its wires. -/
theorem Comparator.apply_congr (c : Comparator n) {u v : Fin n → α} (hi : u c.i = v c.i)
    (hj : u c.j = v c.j) (w : Fin n) (hw : w = c.i ∨ w = c.j) : c.apply u w = c.apply v w := by
  rcases hw with rfl | rfl
  · simp [Comparator.apply, hi, hj]
  · have : c.j ≠ c.i := c.h.ne'
    simp [Comparator.apply, this, hi, hj]

/-- In a list of pairwise disjoint comparators, a wire of comparator `c` ends with `c`'s output. -/
theorem foldl_disjoint_of_mem {cs : List (Comparator n)} (hp : IsParallelLayer cs) {c : Comparator n}
    (hc : c ∈ cs) (v : Fin n → α) (w : Fin n) (hw : w = c.i ∨ w = c.j) :
    cs.foldl (fun acc c ↦ c.apply acc) v w = c.apply v w := by
  induction cs generalizing v with
  | nil => simp at hc
  | cons d ds ih =>
    simp only [IsParallelLayer, List.pairwise_cons] at hp
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · apply foldl_comparators_outside
      intro e he
      have hno := hp.1 e he
      simp only [Comparator.overlaps, not_or] at hno
      rcases hw with rfl | rfl
      · exact ⟨fun h ↦ hno.1 h, fun h ↦ hno.2.1 h⟩
      · exact ⟨fun h ↦ hno.2.2.1 h, fun h ↦ hno.2.2.2 h⟩
    · rw [ih hp.2 hc]
      have hno := hp.1 c hc
      simp only [Comparator.overlaps, not_or] at hno
      apply Comparator.apply_congr _ _ _ w hw
      · exact Comparator.apply_of_ne _ _ (fun h ↦ hno.1 h.symm) (fun h ↦ hno.2.2.1 h.symm)
      · exact Comparator.apply_of_ne _ _ (fun h ↦ hno.2.1 h.symm) (fun h ↦ hno.2.2.2 h.symm)

/-! **Layer semantics** -/

/-- One layer, pointwise: a wire with a partner takes the minimum if it is the smaller wire and
    the maximum otherwise. -/
def Layer.apply (L : Layer n) (v : Fin n → α) : Fin n → α := fun w ↦
  match L.partner w with
  | none => v w
  | some p => if w < p then min (v w) (v p) else max (v w) (v p)

theorem Layer.mem_comparators {L : Layer n} {i j : Fin n} (h : L.partner i = some j) (hij : i < j) :
    (⟨i, j, hij⟩ : Comparator n) ∈ L.comparators := by
  unfold Layer.comparators
  rw [List.mem_filterMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  simp [Layer.comparator, h, hij]

/-- Executing a layer's comparators is `Layer.apply`. -/
theorem Layer.exec_comparators (L : Layer n) (v : Fin n → α) :
    (⟨L.comparators⟩ : ComparatorNetwork n).exec v = L.apply v := by
  funext w
  unfold ComparatorNetwork.exec Layer.apply
  cases hw : L.partner w with
  | none =>
    apply foldl_comparators_outside
    intro c hc
    unfold Layer.comparators at hc
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp hc
    obtain ⟨hci, hcj⟩ := L.comparator_eq_some ha
    subst hci
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h; rw [hw] at hcj; simp at hcj
    · subst h; rw [L.symm _ _ hcj] at hw; simp at hw
  | some p =>
    dsimp only
    rcases lt_or_gt_of_ne (fun h : w = p ↦ L.irrefl w (h ▸ hw)) with hlt | hgt
    · rw [foldl_disjoint_of_mem L.isParallel (L.mem_comparators hw hlt) v w (Or.inl rfl)]
      simp [Comparator.apply, hlt]
    · rw [foldl_disjoint_of_mem L.isParallel (L.mem_comparators (L.symm _ _ hw) hgt) v w (Or.inr rfl)]
      have hne : w ≠ p := hgt.ne'
      simp [Comparator.apply, hne, not_lt.mpr hgt.le, max_comm]

/-- A layered network executes as a fold of `Layer.apply` over its layers. -/
theorem Layered.exec_net (L : Layered n) (v : Fin n → α) :
    L.net.exec v = L.layers.foldl (fun v l ↦ l.apply v) v := by
  have h := ComparatorNetwork.exec_flatMap L.layers (fun l ↦ (⟨l.comparators⟩ : ComparatorNetwork n)) v
  simp only [Layer.exec_comparators] at h
  rw [← h]
  simp [Layered.net, List.flatMap]

end Uniform

end
