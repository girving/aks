module
/-
  # The Run Merger's 0-1 State, Level by Level

  Composing the layer steps of `AKS/Uniform/RunsState.lean`: on the input "label `> t`", the
  first `levelStart + e` layers of the run merger leave `sortedBit j` (`e = 0`) or `midBit j e`
  (`applyMasks_take`). The placement after `τ` layers is the network run on the labels, so its
  entries compare with `t` by these bits (`applyMasks_gt`).
-/

public import AKS.Uniform.RunsState
public import AKS.Uniform.Runs

@[expose] public section

namespace Uniform

variable {D R a l t : ℕ}

/-- Apply the `XOR` layers of masks `ms` in turn. -/
def applyMasks (k : ℕ) (ms : List ℕ) {α : Type*} [LinearOrder α] (v : Fin (2 ^ k) → α) :
    Fin (2 ^ k) → α :=
  ms.foldl (fun v m ↦ (Layer.xor k m).apply v) v

section
variable {k : ℕ} {α : Type*} [LinearOrder α]

theorem applyMasks_nil (v : Fin (2 ^ k) → α) : applyMasks k [] v = v := rfl

theorem applyMasks_cons (m : ℕ) (ms : List ℕ) (v : Fin (2 ^ k) → α) :
    applyMasks k (m :: ms) v = applyMasks k ms ((Layer.xor k m).apply v) := rfl

theorem applyMasks_append (ms ms' : List ℕ) (v : Fin (2 ^ k) → α) :
    applyMasks k (ms ++ ms') v = applyMasks k ms' (applyMasks k ms v) := List.foldl_append ..

/-- Layers commute with monotone maps. -/
theorem Layer.apply_comp {n : ℕ} {β : Type*} [LinearOrder β] (L : Layer n) {φ : α → β}
    (hφ : Monotone φ) (v : Fin n → α) : φ ∘ L.apply v = L.apply (φ ∘ v) := by
  funext w
  simp only [Function.comp, Layer.apply]
  split
  · rfl
  · split
    · exact hφ.map_min
    · exact hφ.map_max

theorem applyMasks_comp {β : Type*} [LinearOrder β] {φ : α → β} (hφ : Monotone φ) :
    ∀ (ms : List ℕ) (v : Fin (2 ^ k) → α), φ ∘ applyMasks k ms v = applyMasks k ms (φ ∘ v)
  | [], _ => rfl
  | m :: ms, v => by
    rw [applyMasks_cons, applyMasks_comp hφ ms, Layer.apply_comp _ hφ, applyMasks_cons]

end

theorem runsMasks_prefix : ∀ {j l : ℕ}, j ≤ l → ∃ rest, runsMasks a l = runsMasks a j ++ rest
  | j, 0, h => ⟨[], by simp [show j = 0 by omega]⟩
  | j, l + 1, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := runsMasks_prefix (j := j) (l := l) (by omega)
      exact ⟨rest ++ _, by rw [runsMasks, hr, List.append_assoc]⟩

theorem take_runsMasks {j e : ℕ} (hj : j < l) (he : e ≤ a + j + 1) :
    (runsMasks a l).take ((runsMasks a j).length + e) =
      runsMasks a j ++ ((2 ^ (a + j + 1) - 1) :: mergeMasks (a + j)).take e := by
  obtain ⟨rest, hr⟩ := runsMasks_prefix (a := a) (Nat.succ_le_of_lt hj)
  rw [hr, runsMasks, List.append_assoc, List.take_length_add_append,
    List.take_append_of_le_length (by simp [length_mergeMasks]; omega)]

/-- The half-cleaners of level `j`. -/
theorem applyMasks_merge {j : ℕ} (hj : j < l) : ∀ i, i ≤ a + j →
    applyMasks (a + l) ((mergeMasks (a + j)).take i) (fun x ↦ midBit D t a j 1 x.val) =
      fun x ↦ midBit D t a j (i + 1) x.val
  | 0, _ => rfl
  | i + 1, hi => by
    rw [List.take_add_one, getElem?_mergeMasks (by omega), Option.toList_some, applyMasks_append,
      applyMasks_merge hj i (by omega), applyMasks_cons, applyMasks_nil,
      show a + j - 1 - i = a + j - (i + 1) by omega]
    funext w
    exact midBit_apply hj (by omega) (by omega) w

variable (hR : R ≤ D * 2 ^ a) (ht : t < R)
include hR ht

/-- The first `e` layers of level `j`. -/
theorem applyMasks_level {j : ℕ} (hj : j < l) {e : ℕ} (he : e ≤ a + j + 1) :
    applyMasks (a + l) (((2 ^ (a + j + 1) - 1) :: mergeMasks (a + j)).take e)
        (fun x ↦ sortedBit D t a j x.val) =
      fun x ↦ if e = 0 then sortedBit D t a j x.val else midBit D t a j e x.val := by
  rcases e with _ | i
  · rfl
  · rw [List.take_succ_cons, applyMasks_cons]
    have c : (Layer.xor (a + l) (2 ^ (a + j + 1) - 1)).apply (fun x ↦ sortedBit D t a j x.val) =
        fun x ↦ midBit D t a j 1 x.val := funext fun w ↦ sortedBit_apply_cross hR ht hj w
    rw [c, applyMasks_merge hj i (by omega)]
    simp

/-- After `j` full levels, blocks of `2^(a + j)` slots are sorted. -/
theorem applyMasks_runs : ∀ j, j ≤ l →
    applyMasks (a + l) (runsMasks a j) (fun x ↦ decide (t < (slotRow D R a l x).val)) =
      fun x ↦ sortedBit D t a j x.val
  | 0, _ => by
    funext x
    simp [runsMasks, applyMasks_nil, slotRow_gt_iff ht, sortedBit, halfZeros, zeros]
  | j + 1, hj => by
    rw [runsMasks, applyMasks_append, applyMasks_runs j (by omega)]
    have := applyMasks_level (l := l) hR ht (j := j) (by omega) (le_refl (a + j + 1))
    rw [List.take_of_length_le (by simp [length_mergeMasks])] at this
    rw [this]
    funext x
    simp [midBit_last]

/-- The 0-1 state after the first `e` layers of level `j`. -/
theorem applyMasks_take {j e : ℕ} (hj : j < l) (he : e ≤ a + j + 1) :
    applyMasks (a + l) ((runsMasks a l).take ((runsMasks a j).length + e))
        (fun x ↦ decide (t < (slotRow D R a l x).val)) =
      fun x ↦ if e = 0 then sortedBit D t a j x.val else midBit D t a j e x.val := by
  rw [take_runsMasks hj he, applyMasks_append, applyMasks_runs hR ht j hj.le,
    applyMasks_level hR ht hj he]

end Uniform

end
