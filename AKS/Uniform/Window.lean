module
/-
  # Cutting a Layered Network Down to a Window of Wires

  `Layered.window L lo n h` keeps the pairs of `L` whose wires are both in `[lo, lo + n)`,
  renumbered from `0`. `Layered.net_window`: its comparator network is exactly
  `L.net.window lo n` (`AKS/Sort/Window.lean`). This generalises `Layered.restrict` (`lo = 0`).
-/

public import AKS.Uniform.Restrict
public import AKS.Sort.Window

@[expose] public section

namespace Uniform

/-- A wire's partner in the window `[lo, lo + n)`, renumbered from `0`, if it has one. -/
def inWindow {m : ℕ} (lo n : ℕ) (p : Fin m) : Option (Fin n) :=
  if hp : lo ≤ p.val ∧ p.val < lo + n then some ⟨p.val - lo, by omega⟩ else none

theorem inWindow_eq_some {m lo n : ℕ} {p : Fin m} {q : Fin n} :
    inWindow lo n p = some q ↔ p.val = lo + q.val := by
  unfold inWindow
  split
  · rename_i hp
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; simp only; omega
    · intro h; exact Fin.ext (by simp only; omega)
  · rename_i hp
    simp only [reduceCtorEq, false_iff]
    intro h; exact hp ⟨by omega, by omega⟩

/-- The pairs of a layer with both wires in `[lo, lo + n)`. -/
def Layer.window {m : ℕ} (L : Layer m) (lo n : ℕ) (h : lo + n ≤ m) : Layer n where
  partner w := (L.partner (windowWire lo h w)).bind (inWindow lo n)
  symm w w' hw := by
    obtain ⟨p, hp, hpw⟩ := Option.bind_eq_some_iff.mp hw
    rw [inWindow_eq_some] at hpw
    have hp' : p = windowWire lo h w' := Fin.ext hpw
    subst hp'
    rw [L.symm _ _ hp, Option.bind_some, inWindow_eq_some]
    rfl
  irrefl w hw := by
    obtain ⟨p, hp, hpw⟩ := Option.bind_eq_some_iff.mp hw
    rw [inWindow_eq_some] at hpw
    have hp' : p = windowWire lo h w := Fin.ext hpw
    subst hp'
    exact L.irrefl _ hp

theorem Layer.comparator_window {m : ℕ} (L : Layer m) (lo n : ℕ) (h : lo + n ≤ m) (w : Fin n) :
    (L.window lo n h).comparator w = (L.comparator (windowWire lo h w)).bind (windowFilter lo n) := by
  unfold Layer.comparator
  simp only [Layer.window]
  have ww : (windowWire lo h w).val = lo + w.val := rfl
  cases hp : L.partner (windowWire lo h w) with
  | none => rfl
  | some p =>
    simp only [Option.bind_some, inWindow]
    by_cases hpn : lo ≤ p.val ∧ p.val < lo + n
    · rw [dite_eq_left_of_eq_true (eq_true hpn)]
      dsimp only
      by_cases hwp : w < ⟨p.val - lo, by omega⟩
      · have hwp' : windowWire lo h w < p := by rw [Fin.lt_def] at hwp ⊢; simp only at hwp; omega
        have hc : lo ≤ (windowWire lo h w).val ∧ p.val < lo + n := ⟨by omega, hpn.2⟩
        rw [dite_eq_left_of_eq_true (eq_true hwp), dite_eq_left_of_eq_true (eq_true hwp'), Option.bind_some,
          windowFilter, dite_eq_left_of_eq_true (eq_true hc)]
        congr 2
        exact Fin.ext (by simp only [ww, Nat.add_sub_cancel_left])
      · have hwp' : ¬ windowWire lo h w < p := by rw [Fin.lt_def] at hwp ⊢; simp only at hwp; omega
        rw [dite_eq_right_of_eq_false (eq_false hwp), dite_eq_right_of_eq_false (eq_false hwp')]
        rfl
    · rw [dite_eq_right_of_eq_false (eq_false hpn)]
      dsimp only
      by_cases hwp : windowWire lo h w < p
      · have hwv := Fin.lt_def.mp hwp
        have hc : ¬(lo ≤ (windowWire lo h w).val ∧ p.val < lo + n) := by omega
        rw [dite_eq_left_of_eq_true (eq_true hwp), Option.bind_some, windowFilter,
          dite_eq_right_of_eq_false (eq_false hc)]
      · rw [dite_eq_right_of_eq_false (eq_false hwp)]
        rfl

/-- Filtering `finRange m` by a function that vanishes outside `[lo, lo + n)` is filtering the
    window. -/
theorem filterMap_finRange_window {β : Type*} {n : ℕ} : ∀ (lo : ℕ) {m : ℕ} (h : lo + n ≤ m)
    (f : Fin m → Option β), (∀ w : Fin m, (w.val < lo ∨ lo + n ≤ w.val) → f w = none) →
    (List.finRange m).filterMap f = (List.finRange n).filterMap (fun w ↦ f (windowWire lo h w))
  | 0, m, h, f, hf => by
    rw [filterMap_finRange_castLE (show n ≤ m by omega) f (fun w hw ↦ hf w (.inr (by omega)))]
    exact congrArg (fun g ↦ List.filterMap g (List.finRange n))
      (funext fun w ↦ congrArg f (Fin.ext (by rw [Fin.val_castLE]; exact (Nat.zero_add _).symm)))
  | lo + 1, 0, h, _, _ => by omega
  | lo + 1, m + 1, h, f, hf => by
    rw [List.finRange_succ, List.filterMap_cons, hf 0 (.inl (by simp)), List.filterMap_map,
      filterMap_finRange_window lo (show lo + n ≤ m by omega) (f ∘ Fin.succ)
        (fun w hw ↦ hf _ (by simp only [Fin.val_succ]; omega))]
    refine congrArg (fun g ↦ List.filterMap g (List.finRange n)) (funext fun w ↦ ?_)
    simp only [Function.comp_apply]
    congr 1
    exact Fin.ext (by simp only [windowWire, Fin.val_succ]; omega)

theorem Layer.comparators_window {m : ℕ} (L : Layer m) (lo n : ℕ) (h : lo + n ≤ m) :
    (L.window lo n h).comparators = L.comparators.filterMap (windowFilter lo n) := by
  unfold Layer.comparators
  rw [List.filterMap_filterMap, filterMap_finRange_window lo h]
  · congr 1
    funext w
    exact L.comparator_window lo n h w
  · intro w hw
    cases hc : L.comparator w with
    | none => rfl
    | some c =>
      obtain ⟨hci, -⟩ := L.comparator_eq_some hc
      have := c.h
      rw [Fin.lt_def] at this
      have hc' : ¬(lo ≤ c.i.val ∧ c.j.val < lo + n) := by rw [hci]; omega
      rw [Option.bind_some, windowFilter, dite_eq_right_of_eq_false (eq_false hc')]

/-- The layers of `L` cut down to the window `[lo, lo + n)`. -/
def Layered.window {m : ℕ} (L : Layered m) (lo n : ℕ) (h : lo + n ≤ m) : Layered n :=
  ⟨L.layers.map (·.window lo n h)⟩

theorem Layered.net_window {m : ℕ} (L : Layered m) (lo n : ℕ) (h : lo + n ≤ m) :
    (L.window lo n h).net = L.net.window lo n := by
  simp only [Layered.net, Layered.window, ComparatorNetwork.window, List.filterMap_flatten,
    List.map_map]
  congr 2
  apply List.map_congr_left
  intro l _
  exact l.comparators_window lo n h

theorem Layered.partner_window {m : ℕ} (L : Layered m) (lo n : ℕ) (h : lo + n ≤ m) (τ : ℕ)
    (w : Fin n) :
    (L.window lo n h).partner τ w = (L.partner τ (windowWire lo h w)).bind (inWindow lo n) := by
  simp only [Layered.partner, Layered.window, List.getElem?_map]
  cases L.layers[τ]? <;> rfl

theorem Layered.length_window {m : ℕ} (L : Layered m) (lo n : ℕ) (h : lo + n ≤ m) :
    (L.window lo n h).layers.length = L.layers.length := by
  simp [Layered.window]

end Uniform

end
