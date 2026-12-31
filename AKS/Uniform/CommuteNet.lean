module
/-
  # Equivalence Under the Network Combinators

  `NetEquiv` is preserved by `scatterEmbed` and `restrictWires`, by reordering blocks on
  disjoint wires (`CEquiv.flatten_perm`), and blocks indexed by part and time can be listed part by
  part or time by time (`CEquiv.transpose`) when different parts use disjoint wires.
-/

public import AKS.Uniform.Commute

@[expose] public section

namespace Uniform

variable {n : ℕ}

namespace CEquiv

/-- Blocks on pairwise disjoint wires can be listed in any order. -/
theorem flatten_perm {L L' : List (List (Comparator n))} (hp : L.Perm L')
    (h : L.Pairwise fun x y ↦ ∀ c ∈ x, ∀ d ∈ y, ¬c.overlaps d) : CEquiv L.flatten L'.flatten := by
  induction hp with
  | nil => exact refl _
  | cons x _ ih => exact append_left x (ih (List.pairwise_cons.mp h).2)
  | swap x y l =>
    have hyx := (List.pairwise_cons.mp h).1 x (by simp)
    simpa [List.append_assoc] using append_right l.flatten (append_comm hyx)
  | trans p₁ _ ih₁ ih₂ =>
    refine trans (ih₁ h) (ih₂ (p₁.pairwise h fun hxy c hc d hd ↦ ?_))
    exact not_overlaps_comm (hxy d hd c hc)

theorem zipWith_map {α β : Type*} (f g : α → List β) :
    ∀ l : List α, List.zipWith (· ++ ·) (l.map f) (l.map g) = l.map (fun x ↦ f x ++ g x)
  | [] => rfl
  | x :: l => by simp [zipWith_map f g l]

/-- Blocks `B p t` with different parts on disjoint wires: part by part is time by time. -/
theorem transpose (D : ℕ) (B : ℕ → ℕ → List (Comparator n))
    (h : ∀ p p' t t', p ≠ p' → ∀ c ∈ B p t, ∀ d ∈ B p' t', ¬c.overlaps d) : ∀ P,
    CEquiv ((List.range P).flatMap fun p ↦ (List.range D).flatMap (B p))
      ((List.range D).flatMap fun t ↦ (List.range P).flatMap fun p ↦ B p t)
  | 0 => by
    have : ((List.range D).flatMap fun t ↦ (List.range 0).flatMap fun p ↦ B p t) = [] :=
      List.flatMap_eq_nil_iff.mpr fun _ _ ↦ by simp
    rw [this]
    simpa using refl ([] : List (Comparator n))
  | P + 1 => by
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine trans (append_right _ (transpose D B h P)) ?_
    have hz := flatten_zip (xs := (List.range D).map fun t ↦ (List.range P).flatMap fun p ↦ B p t)
      (ys := (List.range D).map (B P)) (by simp) (by
        intro x hx y hy c hc d hd
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
        obtain ⟨t', -, rfl⟩ := List.mem_map.mp hy
        obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
        exact h p P t t' (by simp at hp; omega) c hc d hd)
    rw [zipWith_map] at hz
    simp only [List.flatMap_def] at hz ⊢
    simpa only [List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil] using hz

end CEquiv

/-! **Network combinators** -/

theorem NetEquiv.refl (a : ComparatorNetwork n) : NetEquiv a a := CEquiv.refl _

theorem NetEquiv.symm {a b : ComparatorNetwork n} (h : NetEquiv a b) : NetEquiv b a := CEquiv.symm h

theorem NetEquiv.trans {a b c : ComparatorNetwork n} (h : NetEquiv a b) (h' : NetEquiv b c) :
    NetEquiv a c := CEquiv.trans h h'

theorem NetEquiv.scatterEmbed {m : ℕ} {a b : ComparatorNetwork m} (h : NetEquiv a b) (f : Fin m ↪o Fin n) :
    NetEquiv (a.scatterEmbed n f) (b.scatterEmbed n f) := by
  refine CEquiv.map _ (fun c c' hcc ho ↦ hcc ?_) h
  unfold Comparator.overlaps at ho ⊢
  simpa using ho

theorem restrictFilter_val {m k : ℕ} {c : Comparator m} {d : Comparator k}
    (h : restrictFilter k c = some d) : d.i.val = c.i.val ∧ d.j.val = c.j.val := by
  unfold restrictFilter at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨rfl, rfl⟩

theorem NetEquiv.restrictWires {m : ℕ} {a b : ComparatorNetwork m} (h : NetEquiv a b) (k : ℕ)
    (hk : k ≤ m) : NetEquiv (a.restrictWires k hk) (b.restrictWires k hk) := by
  refine CEquiv.filterMap _ (fun c c' d d' hd hd' hcc ho ↦ hcc ?_) h
  obtain ⟨h1, h2⟩ := restrictFilter_val hd
  obtain ⟨h3, h4⟩ := restrictFilter_val hd'
  unfold Comparator.overlaps at ho ⊢
  simp only [Fin.ext_iff, h1, h2, h3, h4] at ho
  rcases ho with ho | ho | ho | ho
  · exact Or.inl (Fin.ext ho)
  · exact Or.inr (Or.inl (Fin.ext ho))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext ho)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext ho)))

end Uniform

end
