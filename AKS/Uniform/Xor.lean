module
/-
  # XOR Layers

  `Layer.xor k m` pairs each wire `w` of `2^k` with `w ^^^ m`. Every layer of bitonic sort is one
  (Batcher 1968): a merge's compare layer at distance `2^j` uses `m = 2^j`, the cross layer of a
  block of `2^s` wires uses `m = 2^s - 1`. So bitonic sort's partner function is a single `XOR`.

  Key results:
  - `Layer.xor_comparators_halves`: for `m < 2^k`, the comparators of `Layer.xor (k + 1) m` are
    those of `Layer.xor k m` on the left half, then on the right half
  - `Layer.xor_comparators_compare`, `Layer.xor_comparators_cross`: the compare and cross layers
-/

public import AKS.Uniform.CommuteUnion
public import AKS.Bitonic.Defs

@[expose] public section

namespace Uniform

/-! **Bits** -/

theorem testBit_two_pow_add {k x : ℕ} (hx : x < 2 ^ k) (i : ℕ) :
    (2 ^ k + x).testBit i = (decide (i = k) || x.testBit i) := by
  rcases lt_trichotomy i k with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp [h.ne]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]; simp
  · have h1 : 2 ^ k + x < 2 ^ i :=
      lt_of_lt_of_le (by rw [pow_succ]; omega) (Nat.pow_le_pow_right (by norm_num) h)
    rw [Nat.testBit_lt_two_pow h1,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) h.le))]
    simp [h.ne']

theorem two_pow_add_xor {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (2 ^ n + a) ^^^ b = 2 ^ n + (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, testBit_two_pow_add ha, testBit_two_pow_add (Nat.xor_lt_two_pow ha hb),
    Nat.testBit_xor]
  by_cases h : i = n
  · subst h; simp [Nat.testBit_lt_two_pow hb]
  · simp [h]

theorem two_pow_add_xor_two_pow_add {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (2 ^ n + a) ^^^ (2 ^ n + b) = a ^^^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, testBit_two_pow_add ha, testBit_two_pow_add hb, Nat.testBit_xor]
  by_cases h : i = n
  · subst h; simp [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]
  · simp [h]

/-- Within `2^n`, `XOR` with all ones is the complement. -/
theorem xor_two_pow_sub_one : ∀ {n x : ℕ}, x < 2 ^ n → x ^^^ (2 ^ n - 1) = 2 ^ n - 1 - x
  | 0, x, hx => by simp at hx; subst hx; rfl
  | n + 1, x, hx => by
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have hpos : 0 < 2 ^ n := by positivity
    have hs : 2 ^ (n + 1) - 1 = 2 ^ n + (2 ^ n - 1) := by omega
    rw [hs]
    by_cases hxn : x < 2 ^ n
    · rw [Nat.xor_comm, two_pow_add_xor (by omega) hxn, Nat.xor_comm, xor_two_pow_sub_one hxn]
      omega
    · obtain ⟨u, rfl⟩ : ∃ u, x = 2 ^ n + u := ⟨x - 2 ^ n, by omega⟩
      rw [two_pow_add_xor_two_pow_add (by omega) (by omega), xor_two_pow_sub_one (by omega)]
      omega

theorem xor_xor_cancel (w m : ℕ) : w ^^^ m ^^^ m = w := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem eq_zero_of_xor_eq_self {w m : ℕ} (h : w ^^^ m = w) : m = 0 := by
  have := congrArg (w ^^^ ·) h
  simpa [← Nat.xor_assoc] using this

/-! **The layer** -/

/-- Pair each wire `w` with `w ^^^ m`; the empty layer unless `0 < m < 2^k`. -/
def Layer.xor (k m : ℕ) : Layer (2 ^ k) where
  partner w := if h : 0 < m ∧ m < 2 ^ k then some ⟨w.val ^^^ m, Nat.xor_lt_two_pow w.isLt h.2⟩
    else none
  symm i j h := by
    split at h
    · rename_i hm
      simp only [Option.some.injEq] at h
      subst h
      simp [hm, xor_xor_cancel]
    · simp at h
  irrefl i := by
    split
    · intro h
      simp only [Option.some.injEq, Fin.ext_iff] at h
      have := eq_zero_of_xor_eq_self h
      omega
    · simp

theorem Layer.xor_comparator (k m : ℕ) (w : Fin (2 ^ k)) :
    (Layer.xor k m).comparator w =
      if h : 0 < m ∧ m < 2 ^ k ∧ w.val < w.val ^^^ m then
        some ⟨w, ⟨w.val ^^^ m, Nat.xor_lt_two_pow w.isLt h.2.1⟩, h.2.2⟩
      else none := by
  unfold Layer.comparator Layer.xor
  by_cases hm : 0 < m ∧ m < 2 ^ k
  · simp only [hm, and_self, ↓reduceDIte]
    by_cases hw : w.val < w.val ^^^ m
    · simp [hw, Fin.lt_def]
    · simp [hw, Fin.lt_def]
  · simp only [hm, ↓reduceDIte]
    exact (dite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hm).symm

/-! **Halves** -/

/-- `finRange n` split at `a`. -/
theorem finRange_split {n : ℕ} (a b : ℕ) (h : a + b = n) :
    List.finRange n = (List.finRange a).map (fun i ↦ ⟨i.val, by omega⟩) ++
      (List.finRange b).map (fun i ↦ ⟨a + i.val, by omega⟩) := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange,
    List.getElem_map]
  split <;> (ext; first | rfl | (simp; omega))

theorem two_pow_succ' (k : ℕ) : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; omega

/-- For `m < 2^k`, the `XOR` layer on `2^(k+1)` wires is the one on `2^k` wires, on each half. -/
theorem Layer.xor_comparators_halves {k m : ℕ} (hm : m < 2 ^ k) :
    (Layer.xor (k + 1) m).comparators =
      ((⟨(Layer.xor k m).comparators⟩ : ComparatorNetwork (2 ^ k)).shiftEmbed (2 ^ (k + 1)) 0
          (by rw [← two_pow_succ']; omega)).comparators ++
        ((⟨(Layer.xor k m).comparators⟩ : ComparatorNetwork (2 ^ k)).shiftEmbed (2 ^ (k + 1))
          (2 ^ k) (by rw [← two_pow_succ'])).comparators := by
  have hk : m < 2 ^ (k + 1) := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold Layer.comparators ComparatorNetwork.shiftEmbed
  simp only
  rw [finRange_split (2 ^ k) (2 ^ k) (two_pow_succ' k), List.filterMap_append,
    List.filterMap_map, List.filterMap_map, List.map_filterMap, List.map_filterMap]
  congr 1
  · refine List.filterMap_congr rfl fun w _ ↦ ?_
    simp only [Function.comp, Layer.xor_comparator]
    by_cases h : 0 < m ∧ w.val < w.val ^^^ m
    · rw [dite_eq_left_of_eq_true (eq_true ⟨h.1, hk, h.2⟩), dite_eq_left_of_eq_true (eq_true ⟨h.1, hm, h.2⟩)]
      simp only [Option.map_some, Option.some.injEq]
      exact Comparator.ext' (by ext; simp) (by ext; simp)
    · rw [dite_eq_right_of_eq_false (eq_false fun h' ↦ h ⟨h'.1, h'.2.2⟩),
        dite_eq_right_of_eq_false (eq_false fun h' ↦ h ⟨h'.1, h'.2.2⟩)]; rfl
  · refine List.filterMap_congr rfl fun w _ ↦ ?_
    simp only [Function.comp, Layer.xor_comparator]
    have hx : (2 ^ k + w.val) ^^^ m = 2 ^ k + (w.val ^^^ m) := two_pow_add_xor w.isLt hm
    by_cases h : 0 < m ∧ w.val < w.val ^^^ m
    · have h3 : (2 ^ k + w.val) < (2 ^ k + w.val) ^^^ m := by rw [hx]; omega
      rw [dite_eq_left_of_eq_true (eq_true ⟨h.1, hk, h3⟩), dite_eq_left_of_eq_true (eq_true ⟨h.1, hm, h.2⟩)]
      simp only [Option.map_some, Option.some.injEq]
      exact Comparator.ext' (by ext; simp) (by ext; simp [hx])
    · have h3 : ¬(0 < m ∧ m < 2 ^ (k + 1) ∧ (2 ^ k + w.val) < (2 ^ k + w.val) ^^^ m) := by
        rw [hx]; exact fun h' ↦ h ⟨h'.1, by omega⟩
      rw [dite_eq_right_of_eq_false (eq_false h3),
        dite_eq_right_of_eq_false (eq_false fun h' ↦ h ⟨h'.1, h'.2.2⟩)]; rfl

/-! **Compare and cross layers** -/

/-- The compare layer at distance `2^k` is the `XOR` layer with mask `2^k`. -/
theorem Layer.xor_comparators_compare (k : ℕ) :
    (Layer.xor (k + 1) (2 ^ k)).comparators = (bitonicCompareLayer k).comparators := by
  have hk : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold Layer.comparators bitonicCompareLayer
  simp only
  rw [finRange_split (2 ^ k) (2 ^ k) (two_pow_succ' k), List.filterMap_append,
    List.filterMap_map, List.filterMap_map]
  have hr : (List.finRange (2 ^ k)).filterMap
      ((Layer.xor (k + 1) (2 ^ k)).comparator ∘ fun i ↦ ⟨2 ^ k + i.val, by omega⟩) = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun w _ ↦ ?_
    simp only [Function.comp, Layer.xor_comparator]
    have hx : (2 ^ k + w.val) ^^^ 2 ^ k = w.val := by
      simpa using two_pow_add_xor_two_pow_add w.isLt (show 0 < 2 ^ k by positivity)
    exact dite_eq_right_of_eq_false (eq_false fun h ↦ by rw [hx] at h; omega)
  rw [hr, List.append_nil, ← List.filterMap_eq_map]
  refine List.filterMap_congr rfl fun w _ ↦ ?_
  simp only [Function.comp, Layer.xor_comparator]
  have hx : w.val ^^^ 2 ^ k = 2 ^ k + w.val := by
    rw [Nat.xor_comm]; simpa using two_pow_add_xor (show 0 < 2 ^ k by positivity) w.isLt
  rw [dite_eq_left_of_eq_true (eq_true ⟨by positivity, hk, by rw [hx]; omega⟩)]
  exact congrArg some (Comparator.ext' (by ext; simp) (by ext; simp [hx]; omega))

/-- The cross layer of `2^(k+1)` wires is the `XOR` layer with mask `2^(k+1) - 1`. -/
theorem Layer.xor_comparators_cross (k : ℕ) :
    (Layer.xor (k + 1) (2 ^ (k + 1) - 1)).comparators = (bitonicCrossLayer k).comparators := by
  have hp := two_pow_succ' k
  have hpos : 0 < 2 ^ k := by positivity
  unfold Layer.comparators bitonicCrossLayer
  simp only
  rw [finRange_split (2 ^ k) (2 ^ k) hp, List.filterMap_append,
    List.filterMap_map, List.filterMap_map]
  have hr : (List.finRange (2 ^ k)).filterMap
      ((Layer.xor (k + 1) (2 ^ (k + 1) - 1)).comparator ∘ fun i ↦ ⟨2 ^ k + i.val, by omega⟩) =
      [] := by
    refine List.filterMap_eq_nil_iff.mpr fun w _ ↦ ?_
    simp only [Function.comp, Layer.xor_comparator]
    have hx : (2 ^ k + w.val) ^^^ (2 ^ (k + 1) - 1) = 2 ^ (k + 1) - 1 - (2 ^ k + w.val) :=
      xor_two_pow_sub_one (by omega)
    exact dite_eq_right_of_eq_false (eq_false fun h ↦ by rw [hx] at h; omega)
  rw [hr, List.append_nil, ← List.filterMap_eq_map]
  refine List.filterMap_congr rfl fun w _ ↦ ?_
  simp only [Function.comp, Layer.xor_comparator]
  have hx : w.val ^^^ (2 ^ (k + 1) - 1) = 2 ^ (k + 1) - 1 - w.val :=
    xor_two_pow_sub_one (by omega)
  rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega, by rw [hx]; omega⟩)]
  exact congrArg some (Comparator.ext' (by ext; simp) (by ext; simp [hx]))

end Uniform

end
