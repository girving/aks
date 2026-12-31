module
/-
  # Cutting a Layered Network Down to Fewer Wires

  `Layered.restrict L n h` keeps the pairs of `L` whose wires are both below `n`.
  `Layered.net_restrict`: its comparator network is exactly `L.net.restrictWires n h`, so
  `restrictWires_sorts` and the top-level construction apply unchanged.
-/

public import AKS.Uniform.Layered
public import AKS.Sort.Shrink

@[expose] public section

namespace Uniform

/-- A wire's partner below `n`, if it has one. -/
def belowPartner {m : ℕ} (n : ℕ) (p : Fin m) : Option (Fin n) :=
  if hp : p.val < n then some ⟨p.val, hp⟩ else none

theorem belowPartner_eq_some {m n : ℕ} {p : Fin m} {q : Fin n} :
    belowPartner n p = some q ↔ p.val = q.val := by
  unfold belowPartner
  split
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; rfl
    · intro h; exact Fin.ext h
  · rename_i hp
    simp only [reduceCtorEq, false_iff]
    intro h; exact hp (h ▸ q.isLt)

/-- The pairs of a layer with both wires below `n`. -/
def Layer.restrict {m : ℕ} (L : Layer m) (n : ℕ) (h : n ≤ m) : Layer n where
  partner w := (L.partner (Fin.castLE h w)).bind (belowPartner n)
  symm w w' hw := by
    obtain ⟨p, hp, hpw⟩ := Option.bind_eq_some_iff.mp hw
    rw [belowPartner_eq_some] at hpw
    have hp' : p = Fin.castLE h w' := Fin.ext hpw
    subst hp'
    rw [L.symm _ _ hp, Option.bind_some, belowPartner_eq_some]
    rfl
  irrefl w hw := by
    obtain ⟨p, hp, hpw⟩ := Option.bind_eq_some_iff.mp hw
    rw [belowPartner_eq_some] at hpw
    have hp' : p = Fin.castLE h w := Fin.ext hpw
    subst hp'
    exact L.irrefl _ hp

theorem Layer.comparator_restrict {m : ℕ} (L : Layer m) (n : ℕ) (h : n ≤ m) (w : Fin n) :
    (L.restrict n h).comparator w = (L.comparator (Fin.castLE h w)).bind (restrictFilter n) := by
  unfold Layer.comparator
  simp only [Layer.restrict]
  cases hp : L.partner (Fin.castLE h w) with
  | none => rfl
  | some p =>
    simp only [Option.bind_some, belowPartner]
    by_cases hpn : p.val < n
    · simp only [hpn, dite_true]
      by_cases hwp : w < ⟨p.val, hpn⟩
      · have hwp' : Fin.castLE h w < p := by rw [Fin.lt_def] at hwp ⊢; simpa using hwp
        simp [hwp, hwp', restrictFilter, hpn, w.isLt]
      · have hwp' : ¬ Fin.castLE h w < p := by rw [Fin.lt_def] at hwp ⊢; simpa using hwp
        simp [hwp, hwp']
    · simp only [hpn, dite_false]
      split <;> simp [restrictFilter, hpn]

/-- Filtering `finRange m` by a function that vanishes from `n` on is filtering `finRange n`. -/
theorem filterMap_finRange_castLE {β : Type*} {n : ℕ} : ∀ {m : ℕ} (h : n ≤ m) (f : Fin m → Option β),
    (∀ w : Fin m, n ≤ w.val → f w = none) →
    (List.finRange m).filterMap f = (List.finRange n).filterMap (fun w ↦ f (Fin.castLE h w))
  | 0, h, f, _ => by
    obtain rfl : n = 0 := by omega
    simp
  | m + 1, h, f, hf => by
    rcases Nat.lt_or_ge n (m + 1) with hlt | hge
    · rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map,
        filterMap_finRange_castLE (Nat.le_of_lt_succ hlt) (f ∘ Fin.castSucc) (fun w hw ↦ hf _ hw)]
      simp [hf (Fin.last m) (by simp; omega)]
    · obtain rfl : n = m + 1 := by omega
      rfl

theorem Layer.comparators_restrict {m : ℕ} (L : Layer m) (n : ℕ) (h : n ≤ m) :
    (L.restrict n h).comparators = L.comparators.filterMap (restrictFilter n) := by
  unfold Layer.comparators
  rw [List.filterMap_filterMap, filterMap_finRange_castLE h]
  · congr 1
    funext w
    exact L.comparator_restrict n h w
  · intro w hw
    cases hc : L.comparator w with
    | none => rfl
    | some c =>
      obtain ⟨hci, -⟩ := L.comparator_eq_some hc
      simp [restrictFilter, hci, show ¬ w.val < n by omega]

/-- The layers of `L` cut down to the first `n` wires. -/
def Layered.restrict {m : ℕ} (L : Layered m) (n : ℕ) (h : n ≤ m) : Layered n :=
  ⟨L.layers.map (·.restrict n h)⟩

theorem Layered.net_restrict {m : ℕ} (L : Layered m) (n : ℕ) (h : n ≤ m) :
    (L.restrict n h).net = L.net.restrictWires n h := by
  simp only [Layered.net, Layered.restrict, ComparatorNetwork.restrictWires, List.filterMap_flatten,
    List.map_map]
  congr 2
  apply List.map_congr_left
  intro l _
  exact l.comparators_restrict n h

theorem Layered.partner_restrict {m : ℕ} (L : Layered m) (n : ℕ) (h : n ≤ m) (τ : ℕ) (w : Fin n) :
    (L.restrict n h).partner τ w = (L.partner τ (Fin.castLE h w)).bind (belowPartner n) := by
  simp only [Layered.partner, Layered.restrict, List.getElem?_map]
  cases L.layers[τ]? <;> rfl

end Uniform

end
