module
/-
  # Sorting Networks Are Halvers

  `ComparatorNetwork.Sorts.isEpsilonHalver`: a sorting network is an `ε`-halver for every `ε ≥ 0`,
  since it maps every permutation to the identity.
-/

public import AKS.Halver.Defs
public import AKS.Sort.Monotone
public import Mathlib.Order.Preorder.Finite

@[expose] public section

open Finset

theorem epsilonInitialHalved_id {α : Type*} [Fintype α] [LinearOrder α] {ε : ℝ} (hε : 0 ≤ ε) :
    EpsilonInitialHalved (id : α → α) ε := by
  intro k hk
  have e : univ.filter (fun pos : α ↦ Fintype.card α / 2 ≤ rank pos ∧ rank (id pos) < k) = ∅ :=
    filter_eq_empty_iff.mpr fun x _ ⟨h1, h2⟩ ↦ by simp only [id] at h2; omega
  rw [e, card_empty, Nat.cast_zero]
  positivity

theorem ComparatorNetwork.Sorts.isEpsilonHalver {n : ℕ} {net : ComparatorNetwork n}
    (h : ComparatorNetwork.Sorts.{0} net) {ε : ℝ} (hε : 0 ≤ ε) : IsEpsilonHalver net ε := by
  intro v
  have hid : net.exec v = id :=
    ((h (Fin n) v).strictMono_of_injective (net.exec_injective v.injective)).eq_id
  rw [hid]
  exact ⟨epsilonInitialHalved_id hε, epsilonInitialHalved_id (α := (Fin n)ᵒᵈ) hε⟩

end
