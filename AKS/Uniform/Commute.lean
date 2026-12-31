module
/-
  # Networks Equal up to Commuting Comparators

  `CEquiv a b`: the comparator lists `a` and `b` differ by swapping adjacent comparators on
  disjoint wires. Such networks execute alike and have the same depth and size, and the relation
  is preserved by appending, flattening, embedding along injective wire maps and restricting
  wires. A uniform family proves its layered network equivalent to an existing construction, so
  every property of the construction carries over and components can be swapped one at a time.
-/

public import AKS.Sort.Depth
public import AKS.Sort.Shrink

@[expose] public section

namespace Uniform

variable {n : ℕ}

/-- Comparator lists equal up to swapping adjacent comparators on disjoint wires. -/
inductive CEquiv : List (Comparator n) → List (Comparator n) → Prop
  | refl (l : List (Comparator n)) : CEquiv l l
  | swap (l₁ l₂ : List (Comparator n)) (c c' : Comparator n) (h : ¬c.overlaps c') :
      CEquiv (l₁ ++ c :: c' :: l₂) (l₁ ++ c' :: c :: l₂)
  | trans {a b c : List (Comparator n)} : CEquiv a b → CEquiv b c → CEquiv a c

theorem not_overlaps_comm {c c' : Comparator n} (h : ¬c.overlaps c') : ¬c'.overlaps c := by
  intro h'
  unfold Comparator.overlaps at h'
  rcases h' with h' | h' | h' | h'
  · exact h (Or.inl h'.symm)
  · exact h (Or.inr (Or.inr (Or.inl h'.symm)))
  · exact h (Or.inr (Or.inl h'.symm))
  · exact h (Or.inr (Or.inr (Or.inr h'.symm)))

namespace CEquiv

theorem symm {a b : List (Comparator n)} (h : CEquiv a b) : CEquiv b a := by
  induction h with
  | refl l => exact refl l
  | swap l₁ l₂ c c' h => exact swap l₁ l₂ c' c (not_overlaps_comm h)
  | trans _ _ ih₁ ih₂ => exact trans ih₂ ih₁

theorem append_left (l : List (Comparator n)) {a b : List (Comparator n)} (h : CEquiv a b) :
    CEquiv (l ++ a) (l ++ b) := by
  induction h with
  | refl _ => exact refl _
  | swap l₁ l₂ c c' h =>
    rw [← List.append_assoc, ← List.append_assoc]; exact swap _ _ c c' h
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂

theorem append_right (l : List (Comparator n)) {a b : List (Comparator n)} (h : CEquiv a b) :
    CEquiv (a ++ l) (b ++ l) := by
  induction h with
  | refl _ => exact refl _
  | swap l₁ l₂ c c' h => simpa using swap l₁ (l₂ ++ l) c c' h
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂

theorem append {a b a' b' : List (Comparator n)} (h : CEquiv a b) (h' : CEquiv a' b') :
    CEquiv (a ++ a') (b ++ b') :=
  trans (append_right a' h) (append_left b h')

theorem cons (c : Comparator n) {a b : List (Comparator n)} (h : CEquiv a b) :
    CEquiv (c :: a) (c :: b) := append_left [c] h

/-- A fold whose step commutes on disjoint comparators is the same on equivalent lists. -/
theorem foldl_eq {β : Type*} (f : β → Comparator n → β)
    (hf : ∀ s c c', ¬c.overlaps c' → f (f s c) c' = f (f s c') c) {a b : List (Comparator n)}
    (h : CEquiv a b) (s : β) : a.foldl f s = b.foldl f s := by
  induction h generalizing s with
  | refl _ => rfl
  | swap l₁ l₂ c c' h => simp [List.foldl_append, hf _ _ _ h]
  | trans _ _ ih₁ ih₂ => exact (ih₁ s).trans (ih₂ s)

theorem length_eq {a b : List (Comparator n)} (h : CEquiv a b) : a.length = b.length := by
  induction h with
  | refl _ => rfl
  | swap => simp
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Maps that keep disjoint comparators disjoint preserve equivalence. -/
theorem map {m : ℕ} (g : Comparator m → Comparator n)
    (hg : ∀ c c', ¬c.overlaps c' → ¬(g c).overlaps (g c')) {a b : List (Comparator m)}
    (h : CEquiv a b) : CEquiv (a.map g) (b.map g) := by
  induction h with
  | refl _ => exact refl _
  | swap l₁ l₂ c c' h => simpa using swap (l₁.map g) (l₂.map g) (g c) (g c') (hg c c' h)
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Partial maps that keep disjoint comparators disjoint preserve equivalence. -/
theorem filterMap {m : ℕ} (g : Comparator m → Option (Comparator n))
    (hg : ∀ c c' d d', g c = some d → g c' = some d' → ¬c.overlaps c' → ¬d.overlaps d')
    {a b : List (Comparator m)} (h : CEquiv a b) : CEquiv (a.filterMap g) (b.filterMap g) := by
  induction h with
  | refl _ => exact refl _
  | swap l₁ l₂ c c' h =>
    simp only [List.filterMap_append, List.filterMap_cons]
    cases hc : g c <;> cases hc' : g c'
    · exact refl _
    · exact refl _
    · exact refl _
    · exact swap _ _ _ _ (hg _ _ _ _ hc hc' h)
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂

theorem flatten {L L' : List (List (Comparator n))} (h : List.Forall₂ CEquiv L L') :
    CEquiv L.flatten L'.flatten := by
  induction h with
  | nil => exact refl _
  | cons h _ ih => exact append h ih

/-- A layer's comparators in any order are equivalent. -/
theorem of_perm {a b : List (Comparator n)} (hp : a.Perm b) (ha : IsParallelLayer a) :
    CEquiv a b := by
  induction hp with
  | nil => exact refl _
  | cons x _ ih => exact cons x (ih (List.pairwise_cons.mp ha).2)
  | swap x y l =>
    have h : ¬y.overlaps x := (List.pairwise_cons.mp ha).1 x (by simp)
    exact swap [] l y x h
  | trans p₁ _ ih₁ ih₂ =>
    exact trans (ih₁ ha) (ih₂ (p₁.pairwise ha fun h ↦ not_overlaps_comm h))

/-- One comparator moves past a list of comparators disjoint from it. -/
theorem move {c : Comparator n} : ∀ {b : List (Comparator n)}, (∀ d ∈ b, ¬c.overlaps d) →
    CEquiv (c :: b) (b ++ [c])
  | [], _ => refl _
  | d :: b, h =>
    trans (swap [] b c d (h d (by simp)))
      (cons d (move fun d' hd' ↦ h d' (List.mem_cons_of_mem _ hd')))

/-- Lists on disjoint wires commute. -/
theorem append_comm {b : List (Comparator n)} : ∀ {a : List (Comparator n)},
    (∀ c ∈ a, ∀ d ∈ b, ¬c.overlaps d) → CEquiv (a ++ b) (b ++ a)
  | [], _ => by simpa using refl b
  | c :: a, h => by
    have h1 : CEquiv (c :: (a ++ b)) (c :: (b ++ a)) :=
      cons c (append_comm fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc'))
    have h2 : CEquiv (c :: b) (b ++ [c]) := move (h c (by simp))
    have h3 := append_right a h2
    simp only [List.cons_append, List.append_assoc] at h1 h3 ⊢
    exact trans h1 h3

/-- Interleaving blocks: `x₁ … x_D y₁ … y_D ≈ x₁ y₁ … x_D y_D` when every `x` is disjoint
    from every `y`. -/
theorem flatten_zip : ∀ {xs ys : List (List (Comparator n))}, xs.length = ys.length →
    (∀ x ∈ xs, ∀ y ∈ ys, ∀ c ∈ x, ∀ d ∈ y, ¬c.overlaps d) →
    CEquiv (xs.flatten ++ ys.flatten) (List.zipWith (· ++ ·) xs ys).flatten
  | [], [], _, _ => by simpa using refl _
  | x :: xs, y :: ys, hl, h => by
    simp only [List.flatten_cons, List.zipWith_cons_cons, List.append_assoc]
    refine append_left x ?_
    have hc : CEquiv (xs.flatten ++ y) (y ++ xs.flatten) := append_comm fun c hc d hd ↦ by
      obtain ⟨x', hx', hc⟩ := List.mem_flatten.mp hc
      exact h x' (List.mem_cons_of_mem _ hx') y (by simp) c hc d hd
    have := append_right ys.flatten hc
    simp only [List.append_assoc] at this
    refine trans this (append_left y ?_)
    exact flatten_zip (by simpa using hl) fun x' hx' y' hy' ↦
      h x' (List.mem_cons_of_mem _ hx') y' (List.mem_cons_of_mem _ hy')

end CEquiv

/-! **Execution, depth and size** -/

theorem Comparator.apply_comm {α : Type*} [LinearOrder α] {c c' : Comparator n}
    (h : ¬c.overlaps c') (v : Fin n → α) : c'.apply (c.apply v) = c.apply (c'.apply v) := by
  unfold Comparator.overlaps at h
  simp only [not_or] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  funext w
  simp only [Comparator.apply]
  split_ifs <;> subst_vars <;> simp_all

theorem depthStep_comm {c c' : Comparator n} (h : ¬c.overlaps c') (s : (Fin n → ℕ) × ℕ) :
    depthStep (depthStep s c) c' = depthStep (depthStep s c') c := by
  unfold Comparator.overlaps at h
  simp only [not_or] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hi := c.h.ne
  have hi' := c'.h.ne
  simp only [depthStep, Function.update_apply, Prod.mk.injEq]
  constructor
  · funext w
    simp only [Function.update_apply]
    split_ifs <;> subst_vars <;> simp_all
  · simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, h1, h2, h3, h4]
    omega

/-- Equivalent networks. -/
def NetEquiv (a b : ComparatorNetwork n) : Prop := CEquiv a.comparators b.comparators

theorem NetEquiv.exec_eq {α : Type*} [LinearOrder α] {a b : ComparatorNetwork n} (h : NetEquiv a b)
    (v : Fin n → α) : a.exec v = b.exec v :=
  CEquiv.foldl_eq _ (fun _ _ _ h ↦ Comparator.apply_comm h _) h v

theorem NetEquiv.depth_eq {a b : ComparatorNetwork n} (h : NetEquiv a b) : a.depth = b.depth := by
  unfold ComparatorNetwork.depth
  rw [CEquiv.foldl_eq _ (fun _ _ _ h ↦ depthStep_comm h _) h]

theorem NetEquiv.size_eq {a b : ComparatorNetwork n} (h : NetEquiv a b) : a.size = b.size :=
  CEquiv.length_eq h

theorem NetEquiv.sorts.{u} {a b : ComparatorNetwork n} (h : NetEquiv a b) (hb : b.Sorts.{u}) :
    a.Sorts.{u} := by
  intro α _ v
  rw [h.exec_eq]
  exact hb α v

end Uniform

end
