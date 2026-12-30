module
/-
  # Moving the Wires of a Network

  Placing the wires of a network by an injective map `f` that is not monotone gives comparators
  that point the wrong way. `untangle` turns each such comparator around and exchanges the two
  wires from then on, following Knuth, *The Art of Computer Programming*, Vol. 3, exercise
  5.3.4-16. The result computes the same values up to a final placement, at the same depth.

  Key results:
  - `untangle_exec`, `untangle_depth`
  - `ComparatorNetwork.place_monotone`: if the original network sorts, and the inputs include the
    sorted ones, then the final placement is in order. Wires `R` and above are padding.
-/

public import AKS.Sort.Depth
public import AKS.Sort.Shrink

@[expose] public section

variable {m n : ℕ}

/-- Place the wires by `f`, keeping every comparator in order. Also returns the final placement. -/
def untangle (f : Fin m → Fin n) : List (Comparator m) → List (Comparator n) × (Fin m → Fin n)
  | [] => ([], f)
  | c :: cs =>
    if h : f c.i < f c.j then
      (⟨f c.i, f c.j, h⟩ :: (untangle f cs).1, (untangle f cs).2)
    else if h : f c.j < f c.i then
      (⟨f c.j, f c.i, h⟩ :: (untangle (f ∘ Equiv.swap c.i c.j) cs).1,
        (untangle (f ∘ Equiv.swap c.i c.j) cs).2)
    else untangle f cs

theorem untangle_range (f : Fin m → Fin n) (cs : List (Comparator m)) :
    Set.range (untangle f cs).2 = Set.range f := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    unfold untangle
    split_ifs
    · exact ih f
    · exact (ih _).trans (EquivLike.range_comp f (Equiv.swap c.i c.j))
    · exact ih f

theorem swap_apply_cases (c : Comparator m) (k : Fin m) :
    (k = c.i ∧ Equiv.swap c.i c.j k = c.j) ∨ (k = c.j ∧ Equiv.swap c.i c.j k = c.i) ∨
      (k ≠ c.i ∧ k ≠ c.j ∧ Equiv.swap c.i c.j k = k) := by
  by_cases hi : k = c.i
  · exact .inl ⟨hi, by rw [hi, Equiv.swap_apply_left]⟩
  · by_cases hj : k = c.j
    · exact .inr (.inl ⟨hj, by rw [hj, Equiv.swap_apply_right]⟩)
    · exact .inr (.inr ⟨hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj⟩)

theorem untangle_exec {α : Type*} [LinearOrder α] {f : Fin m → Fin n} (hf : Function.Injective f)
    (cs : List (Comparator m)) (v : Fin n → α) :
    (⟨(untangle f cs).1⟩ : ComparatorNetwork n).exec v ∘ (untangle f cs).2 =
      (⟨cs⟩ : ComparatorNetwork m).exec (v ∘ f) := by
  simp only [ComparatorNetwork.exec]
  induction cs generalizing f v with
  | nil => rfl
  | cons c cs ih =>
    have ij : c.i ≠ c.j := c.h.ne
    unfold untangle
    split_ifs with h h'
    · simp only [List.foldl_cons]
      rw [ih hf]
      congr 1
      funext k
      simp only [Comparator.apply, Function.comp, hf.eq_iff]
    · simp only [List.foldl_cons]
      rw [ih (hf.comp (Equiv.swap c.i c.j).injective)]
      congr 1
      funext k
      simp only [Comparator.apply, Function.comp, hf.eq_iff]
      rcases swap_apply_cases c k with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨hi, hj, e⟩
      · simp only [e, ite_true, min_comm]
      · simp only [e, ij, ij.symm, ite_true, ite_false, max_comm]
      · simp only [e, hi, hj, ite_false]
    · exact absurd (hf (le_antisymm (not_lt.mp h') (not_lt.mp h))) ij

theorem untangle_depth {f : Fin m → Fin n} (hf : Function.Injective f) (cs : List (Comparator m)) :
    (⟨(untangle f cs).1⟩ : ComparatorNetwork n).depth = (⟨cs⟩ : ComparatorNetwork m).depth := by
  have key : ∀ (w : Fin n → ℕ) (d : ℕ), ((untangle f cs).1.foldl depthStep (w, d)).2 =
      (cs.foldl depthStep (w ∘ f, d)).2 := by
    induction cs generalizing f with
    | nil => exact fun _ _ ↦ rfl
    | cons c cs ih =>
      intro w d
      have ij : c.i ≠ c.j := c.h.ne
      unfold untangle
      split_ifs with h h'
      · simp only [List.foldl_cons]
        rw [← Prod.mk.eta (p := depthStep (w, d) _), ih hf]
        congr 2
        refine Prod.ext (funext fun k ↦ ?_) rfl
        simp only [depthStep, Function.comp, Function.update_apply, hf.eq_iff]
      · simp only [List.foldl_cons]
        rw [← Prod.mk.eta (p := depthStep (w, d) _),
          ih (hf.comp (Equiv.swap c.i c.j).injective)]
        congr 2
        refine Prod.ext (funext fun k ↦ ?_) ?_
        · simp only [depthStep, Function.comp, Function.update_apply, hf.eq_iff]
          rcases swap_apply_cases c k with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨hi, hj, e⟩
          · simp only [e, ij, ij.symm, ite_true, ite_false, max_comm]
          · simp only [e, ij, ij.symm, ite_true, ite_false, max_comm]
          · simp only [e, hi, hj, ite_false]
        · simp only [depthStep, Function.comp, max_comm]
      · exact absurd (hf (le_antisymm (not_lt.mp h') (not_lt.mp h))) ij
  exact key _ _

/-- Place the wires of `net` by `f`, then drop wires `R` and above. -/
def ComparatorNetwork.place (net : ComparatorNetwork m) (f : Fin m → Fin n) (R : ℕ) (hR : R ≤ n) :
    ComparatorNetwork R :=
  (⟨(untangle f net.comparators).1⟩ : ComparatorNetwork n).restrictWires R hR

theorem ComparatorNetwork.place_depth_le (net : ComparatorNetwork m) {f : Fin m → Fin n}
    (hf : Function.Injective f) {R : ℕ} (hR : R ≤ n) : (net.place f R hR).depth ≤ net.depth :=
  (restrictWires_depth_le _ R hR).trans (untangle_depth hf net.comparators).le

/-- Extend a 0-1 input by ones. -/
def padOnes {R : ℕ} (v : Fin R → Bool) (n : ℕ) (x : Fin n) : Bool :=
  if h : x.val < R then v ⟨x.val, h⟩ else true

/-- If `net` sorts the inputs `S`, and these include the sorted inputs, then so does `net` with
    its wires moved. -/
theorem ComparatorNetwork.place_monotone (net : ComparatorNetwork m) {f : Fin m → Fin n}
    (hf : Function.Injective f) {R : ℕ} (hR : R ≤ n) (hr : ∀ x : Fin n, x.val < R → x ∈ Set.range f)
    (S : (Fin R → Bool) → Prop) (hS : ∀ v, Monotone v → S v)
    (hnet : ∀ v, S v → Monotone (net.exec (padOnes v n ∘ f))) {v : Fin R → Bool} (hv : S v) :
    Monotone ((net.place f R hR).exec v) := by
  set g := (untangle f net.comparators).2 with hg
  set big : ComparatorNetwork n := ⟨(untangle f net.comparators).1⟩ with hbig
  have run : ∀ w : Fin n → Bool, big.exec w ∘ g = net.exec (w ∘ f) := fun w ↦
    untangle_exec hf net.comparators w
  have small : ∀ x : Fin R, (net.place f R hR).exec v x =
      big.exec (padOnes v n) ⟨x.val, x.isLt.trans_le hR⟩ := fun x ↦
    (restrictWires_exec_agree hR big (padOnes v n) v (fun i ↦ by simp [padOnes])
      (fun i hi j _ ↦ by simp [padOnes, not_lt.mpr hi]) x).symm
  -- Sorted inputs show that the final placement is in order
  have order : ∀ x y, (g x).val < (g y).val → (g y).val < R → x < y := by
    intro x y xy yR
    by_contra yx
    let t : Fin R → Bool := fun z ↦ decide ((g y).val ≤ z.val)
    have ht : Monotone t := fun a b ab ↦ by
      simp only [t, Bool.le_iff_imp, decide_eq_true_eq]
      exact fun h ↦ h.trans ab
    have pt : padOnes t n = fun z ↦ decide ((g y).val ≤ z.val) := by
      funext z
      unfold padOnes
      split_ifs with h
      · rfl
      · exact (decide_eq_true (by omega)).symm
    have mt : Monotone (padOnes t n) := by
      rw [pt]
      intro a b ab
      simp only [Bool.le_iff_imp, decide_eq_true_eq]
      exact fun h ↦ h.trans ab
    have h := hnet t (hS t ht) (not_lt.mp yx)
    rw [← run, big.exec_eq_of_monotone mt, pt] at h
    simp only [Function.comp, Bool.le_iff_imp, decide_eq_true_eq, le_refl, true_implies] at h
    omega
  intro a b ab
  rcases ab.eq_or_lt with rfl | ab
  · exact le_rfl
  have mem : ∀ x : Fin R, ∃ y, g y = ⟨x.val, x.isLt.trans_le hR⟩ := fun x ↦ by
    have := hr ⟨x.val, x.isLt.trans_le hR⟩ x.isLt
    rwa [← untangle_range f net.comparators] at this
  obtain ⟨x, hx⟩ := mem a
  obtain ⟨y, hy⟩ := mem b
  have xy : x < y := order x y (by rw [hx, hy]; exact ab) (by rw [hy]; exact b.isLt)
  rw [small, small, ← hx, ← hy]
  have := hnet v hv xy.le
  rwa [← run] at this

end
