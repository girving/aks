module
/-
  # Padded Halvers on a Prefix or Suffix

  A halver on `2 s` wires, cut down to `ℓ` of them with `s ≤ ℓ ≤ 2 s`, still halves when the cut
  wires are imagined to hold `⊤` (prefix) or `⊥` (suffix): comparators touching them would never
  move anything. This lets the separator halve a prefix or suffix of any length, odd included,
  with the split wherever it likes in the upper half.

  Key results:
  - `prefix_window_near_bound`: small values left in `[s, ℓ)` by a prefix window
  - `suffix_window_near_bound`: large values left in `[n - ℓ, n - s)` by a suffix window
-/

public import AKS.Halver.BoolBound
public import AKS.Halver.BlockPadHalver
public import AKS.Separator.FromHalverDefs
public import AKS.Sort.Window

@[expose] public section

open Finset

/-- A halver window on the prefix `[0, ℓ)` with split `s` leaves at most `ε₀ · t` values below
    `t` in `[s, ℓ)`, when `t ≤ s`. -/
theorem prefix_window_near_bound {n s ℓ : ℕ} (net : ComparatorNetwork (2 * s)) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hnet : IsEpsilonHalver net ε₀) (hℓ : ℓ ≤ 2 * s) (hfit : 0 + ℓ ≤ n)
    (v : Fin n → Fin n) (hv : Function.Injective v) (t : ℕ) (ht : t ≤ s) :
    (#{pos : Fin n | s ≤ pos.val ∧ pos.val < ℓ ∧
      (((net.window 0 ℓ).shiftEmbed n 0 hfit).exec v pos).val < t} : ℝ) ≤ ε₀ * t := by
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · have e : #{pos : Fin n | s ≤ pos.val ∧ pos.val < ℓ ∧
        (((net.window 0 ℓ).shiftEmbed n 0 hfit).exec v pos).val < t} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro _ _ h; omega
    rw [e, Nat.cast_zero]; exact mul_nonneg hε₀ (Nat.cast_nonneg _)
  set W := (net.window 0 ℓ).shiftEmbed n 0 hfit
  set g : Fin n → Bool := fun x ↦ decide (t ≤ x.val)
  set u : Fin ℓ → Bool := fun j ↦ g (v ⟨0 + j.val, by omega⟩)
  have hw : 0 + ℓ ≤ 2 * s := by omega
  set V : Fin (2 * s) → Bool := padBool 0 ℓ u
  -- the run on the real wires is the padded run on its window
  have hrun : ∀ i : Fin ℓ, g (W.exec v ⟨0 + i.val, by omega⟩) = net.exec V (windowWire 0 hw i) := by
    intro i
    have e1 := congrFun (W.exec_comp_mono (threshold_monotone t) v) ⟨0 + i.val, by omega⟩
    simp only [Function.comp] at e1
    change _ = g _ at e1
    rw [← e1, ComparatorNetwork.shiftEmbed_exec_inside]
    exact (window_exec hw net V u (padBool_padded 0 u) (padBool_window hw u) _).symm
  have hzeros : countZeros u ≤ t := by
    unfold countZeros
    have := injective_count_lt_le (fun j : Fin ℓ ↦ v ⟨0 + j.val, by omega⟩)
      (fun a b e ↦ Fin.ext (by have := hv e; simp only [Fin.mk.injEq] at this; omega)) t
    refine le_of_eq_of_le ?_ this
    congr 1; ext j
    simp only [mem_filter, mem_univ, true_and, u, g, decide_eq_false_iff_not, not_le]
  have hV : countZeros V = countZeros u := by
    rw [countZeros_padBool hw u, Nat.zero_add]
  have hcard : #{pos : Fin n | s ≤ pos.val ∧ pos.val < ℓ ∧ (W.exec v pos).val < t} ≤
      #{p : Fin (2 * s) | s ≤ p.val ∧ net.exec V p = false} := by
    refine card_le_card_of_injOn
      (fun pos ↦ if h : pos.val < 2 * s then ⟨pos.val, h⟩ else ⟨0, by omega⟩) ?_ ?_
    · intro pos hp
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hp ⊢
      obtain ⟨h1, h2, h3⟩ := hp
      have hp' : pos.val < 2 * s := by omega
      simp only [hp', ↓reduceDIte]
      refine ⟨h1, ?_⟩
      have := hrun ⟨pos.val, h2⟩
      rw [show (⟨0 + pos.val, _⟩ : Fin n) = pos from Fin.ext (Nat.zero_add _)] at this
      simp only [g, decide_eq_false_iff_not.mpr (not_le.mpr h3)] at this
      convert this.symm using 2
      exact Fin.ext (by simp [windowWire])
    · intro a ha b hb e
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha hb
      have ha' : a.val < 2 * s := by omega
      have hb' : b.val < 2 * s := by omega
      simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at e
      exact Fin.ext e
  have hVs : countZeros V ≤ s := by omega
  calc (#{pos : Fin n | s ≤ pos.val ∧ pos.val < ℓ ∧ (W.exec v pos).val < t} : ℝ)
      ≤ #{p : Fin (2 * s) | s ≤ p.val ∧ net.exec V p = false} := by exact_mod_cast hcard
    _ ≤ ε₀ * countZeros V := hnet.bool_initial V hVs
    _ ≤ ε₀ * t := by rw [hV]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hzeros) hε₀

/-- A halver window on the suffix `[n - ℓ, n)` with split `s` leaves at most `ε₀ · (n - th)`
    values at least `th` in `[n - ℓ, n - s)`, when `n - th ≤ s`. -/
theorem suffix_window_near_bound {n s ℓ : ℕ} (net : ComparatorNetwork (2 * s)) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hnet : IsEpsilonHalver net ε₀) (hs : s ≤ ℓ) (hℓ : ℓ ≤ 2 * s)
    (hfit : (n - ℓ) + ℓ ≤ n) (v : Fin n → Fin n) (hv : Function.Injective v) (th : ℕ)
    (ht : n - th ≤ s) :
    (#{pos : Fin n | n - ℓ ≤ pos.val ∧ pos.val < n - s ∧
      th ≤ (((net.window (2 * s - ℓ) ℓ).shiftEmbed n (n - ℓ) hfit).exec v pos).val} : ℝ) ≤
      ε₀ * (n - th : ℕ) := by
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · have e : #{pos : Fin n | n - ℓ ≤ pos.val ∧ pos.val < n - s ∧
        th ≤ (((net.window (2 * s - ℓ) ℓ).shiftEmbed n (n - ℓ) hfit).exec v pos).val} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro x _ h
      have := (((net.window (2 * s - ℓ) ℓ).shiftEmbed n (n - ℓ) hfit).exec v x).isLt; omega
    rw [e, Nat.cast_zero]; exact mul_nonneg hε₀ (Nat.cast_nonneg _)
  set W := (net.window (2 * s - ℓ) ℓ).shiftEmbed n (n - ℓ) hfit
  set g : Fin n → Bool := fun x ↦ decide (th ≤ x.val)
  set u : Fin ℓ → Bool := fun j ↦ g (v ⟨n - ℓ + j.val, by omega⟩)
  have hw : (2 * s - ℓ) + ℓ ≤ 2 * s := by omega
  set V : Fin (2 * s) → Bool := padBool (2 * s - ℓ) ℓ u
  have hrun : ∀ i : Fin ℓ, g (W.exec v ⟨n - ℓ + i.val, by omega⟩) =
      net.exec V (windowWire (2 * s - ℓ) hw i) := by
    intro i
    have e1 := congrFun (W.exec_comp_mono (threshold_monotone th) v) ⟨n - ℓ + i.val, by omega⟩
    simp only [Function.comp] at e1
    change _ = g _ at e1
    rw [← e1, ComparatorNetwork.shiftEmbed_exec_inside]
    exact (window_exec hw net V u (padBool_padded _ u) (padBool_window hw u) _).symm
  have hones : countOnes u ≤ n - th := by
    unfold countOnes
    have := injective_count_ge_le (fun j : Fin ℓ ↦ v ⟨n - ℓ + j.val, by omega⟩)
      (fun a b e ↦ Fin.ext (by have := hv e; simp only [Fin.mk.injEq] at this; omega)) (n - th)
    refine le_of_eq_of_le ?_ this
    congr 1; ext j
    have := (v ⟨n - ℓ + j.val, by omega⟩).isLt
    simp only [mem_filter, mem_univ, true_and, u, g, decide_eq_true_eq]
    omega
  have hV : countOnes V = countOnes u := by
    rw [countOnes_padBool hw u, show 2 * s - (2 * s - ℓ + ℓ) = 0 by omega, Nat.zero_add]
  have hcard : #{pos : Fin n | n - ℓ ≤ pos.val ∧ pos.val < n - s ∧ th ≤ (W.exec v pos).val} ≤
      #{p : Fin (2 * s) | p.val < s ∧ net.exec V p = true} := by
    refine card_le_card_of_injOn (fun pos ↦ if h : 2 * s - ℓ + (pos.val - (n - ℓ)) < 2 * s then
      ⟨2 * s - ℓ + (pos.val - (n - ℓ)), h⟩ else ⟨0, by omega⟩) ?_ ?_
    · intro pos hp
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hp ⊢
      obtain ⟨h1, h2, h3⟩ := hp
      have hp' : 2 * s - ℓ + (pos.val - (n - ℓ)) < 2 * s := by omega
      simp only [hp', ↓reduceDIte]
      refine ⟨by show 2 * s - ℓ + (pos.val - (n - ℓ)) < s; omega, ?_⟩
      have := hrun ⟨pos.val - (n - ℓ), by omega⟩
      rw [show (⟨n - ℓ + (pos.val - (n - ℓ)), _⟩ : Fin n) = pos from Fin.ext (by simp; omega)]
        at this
      simp only [g, decide_eq_true h3] at this
      convert this.symm using 2
      exact Fin.ext (by simp [windowWire])
    · intro a ha b hb e
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha hb
      have ha' : 2 * s - ℓ + (a.val - (n - ℓ)) < 2 * s := by omega
      have hb' : 2 * s - ℓ + (b.val - (n - ℓ)) < 2 * s := by omega
      simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at e
      exact Fin.ext (by omega)
  have hVs : countOnes V ≤ s := by omega
  calc (#{pos : Fin n | n - ℓ ≤ pos.val ∧ pos.val < n - s ∧ th ≤ (W.exec v pos).val} : ℝ)
      ≤ #{p : Fin (2 * s) | p.val < s ∧ net.exec V p = true} := by exact_mod_cast hcard
    _ ≤ ε₀ * countOnes V := hnet.bool_final V hVs
    _ ≤ ε₀ * (n - th : ℕ) := by
        rw [hV]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hones) hε₀

end
