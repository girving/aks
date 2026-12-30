module
/-
  # Halvers on 0-1 Inputs

  An `ε`-halver on `2 s` wires, fed a 0-1 input with at most `s` zeros, leaves at most `ε` times
  that many zeros in the upper half; dually for ones in the lower half. The 0-1 input is the
  threshold image of a permutation, and the network commutes with the threshold.

  Key results:
  - `IsEpsilonHalver.bool_initial`: zeros left in the upper half
  - `IsEpsilonHalver.bool_final`: ones left in the lower half
-/

public import AKS.Halver.BlockNet
public import AKS.Halver.Defs

@[expose] public section

open Finset

/-- The wires below `a`. -/
theorem card_fin_val_lt {R : ℕ} (a : ℕ) (ha : a ≤ R) : #{r : Fin R | r.val < a} = a := by
  rw [← card_map Fin.valEmbedding]
  refine (congrArg card ?_).trans (card_range a)
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩

/-- Every 0-1 input is the threshold image of a permutation: the wires holding `false` map to
    the values below the number of zeros. -/
theorem exists_perm_threshold {N : ℕ} (V : Fin N → Bool) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, decide (countZeros V ≤ (σ i).val) = V i := by
  classical
  set k := countZeros V
  have hk : k ≤ N := countZeros_le V
  have c1 : Fintype.card {i : Fin N // V i = false} = Fintype.card {j : Fin N // j.val < k} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (card_fin_val_lt k hk).symm
  have c2 : Fintype.card {i : Fin N // ¬V i = false} =
      Fintype.card {j : Fin N // ¬j.val < k} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, c1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq c1) (Fintype.equivOfCardEq c2), fun i ↦ ?_⟩
  by_cases h : V i = false
  · have := ((Fintype.equivOfCardEq c1) ⟨i, h⟩).2
    simp [Equiv.subtypeCongr, h]
    omega
  · have := ((Fintype.equivOfCardEq c2) ⟨i, h⟩).2
    simp only [Bool.not_eq_false] at h
    simp [Equiv.subtypeCongr, h]
    omega

/-- The threshold map `x ↦ (k ≤ x)` is monotone. -/
theorem threshold_monotone {N : ℕ} (k : ℕ) : Monotone (fun x : Fin N ↦ decide (k ≤ x.val)) :=
  fun a b ab ↦ by
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    exact fun h ↦ h.trans ab

/-- A network run on a threshold image is the threshold image of the run. -/
theorem exec_threshold {N : ℕ} (net : ComparatorNetwork N) (σ : Fin N → Fin N) (k : ℕ) :
    net.exec (fun i ↦ decide (k ≤ (σ i).val)) = fun i ↦ decide (k ≤ (net.exec σ i).val) :=
  net.exec_comp_mono (threshold_monotone k) σ

/-- An `ε`-halver on `2 s` wires leaves at most `ε` times the zeros in its upper half, for a 0-1
    input with at most `s` zeros. -/
theorem IsEpsilonHalver.bool_initial {s : ℕ} {net : ComparatorNetwork (2 * s)} {ε : ℝ}
    (h : IsEpsilonHalver net ε) (V : Fin (2 * s) → Bool) (hk : countZeros V ≤ s) :
    (#{pos : Fin (2 * s) | s ≤ pos.val ∧ net.exec V pos = false} : ℝ) ≤ ε * countZeros V := by
  obtain ⟨σ, hσ⟩ := exists_perm_threshold V
  set k := countZeros V
  have hV : V = fun i ↦ decide (k ≤ (σ i).val) := funext fun i ↦ (hσ i).symm
  have hb := (h σ).1 k (by simpa using hk)
  simp only [Fintype.card_fin, rank_fin_val, show 2 * s / 2 = s by omega] at hb
  have hex : net.exec V = fun i ↦ decide (k ≤ (net.exec σ i).val) := by
    conv_lhs => rw [hV]
    exact exec_threshold _ _ _
  refine le_of_eq_of_le ?_ hb
  rw [hex]
  congr 2
  ext pos
  simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not, not_le]

/-- An `ε`-halver on `2 s` wires leaves at most `ε` times the ones in its lower half, for a 0-1
    input with at most `s` ones. -/
theorem IsEpsilonHalver.bool_final {s : ℕ} {net : ComparatorNetwork (2 * s)} {ε : ℝ}
    (h : IsEpsilonHalver net ε) (V : Fin (2 * s) → Bool) (ho : countOnes V ≤ s) :
    (#{pos : Fin (2 * s) | pos.val < s ∧ net.exec V pos = true} : ℝ) ≤ ε * countOnes V := by
  obtain ⟨σ, hσ⟩ := exists_perm_threshold V
  have hsum : countZeros V + countOnes V = 2 * s := by
    unfold countZeros countOnes
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * s))))
      (fun i ↦ V i = false)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_false] at this
    exact this
  have hV : V = fun i ↦ decide (countZeros V ≤ (σ i).val) := funext fun i ↦ (hσ i).symm
  have hb := (h σ).2.val_bound (countOnes V) ho
  rw [show 2 * s - countOnes V = countZeros V by omega] at hb
  have hex : net.exec V = fun i ↦ decide (countZeros V ≤ (net.exec σ i).val) := by
    conv_lhs => rw [hV]
    exact exec_threshold _ _ _
  refine le_of_eq_of_le ?_ hb
  rw [hex]
  congr 2

end
