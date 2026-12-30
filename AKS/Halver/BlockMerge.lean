module
/-
  # Merging Interleaved Runs

  The merger of the block halver: the input has `D * J` rows, and for each `i < D` the rows
  `i, i + D, i + 2 D, ...` are ascending. We pad `D` and `J` to powers of two `2^l` and `2^a`, lay
  the runs out one after another, and run the last `l` levels of bitonic sort. The depth is
  `(a + 1) + ... + (a + l)`, against `1 + ... + (a + l)` to sort from scratch.
-/

public import AKS.Bitonic.Correctness
public import AKS.Bitonic.Depth
public import AKS.Halver.BlockNet
public import AKS.Sort.Untangle

@[expose] public section

variable {D J a l : ℕ}

theorem row_lt {D J i j : ℕ} (hi : i < D) (hj : j < J) : i + D * j < D * J := by
  have := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at this
  omega

/-- Slot `i * 2^a + j` holds row `i + D * j` if there is one, else padding. -/
def slotRow (D J a l : ℕ) (x : Fin (2^(a+l))) : Fin (D * J + 2^(a+l)) :=
  if h : x.val / 2^a < D ∧ x.val % 2^a < J then
    ⟨x.val / 2^a + D * (x.val % 2^a), Nat.lt_add_right _ (row_lt h.1 h.2)⟩
  else ⟨D * J + x.val, Nat.add_lt_add_left x.isLt _⟩

theorem slotRow_val (x : Fin (2^(a+l))) (h : x.val / 2^a < D ∧ x.val % 2^a < J) :
    (slotRow D J a l x).val = x.val / 2^a + D * (x.val % 2^a) := by
  unfold slotRow; rw [dite_eq_left h]

theorem slotRow_val' (x : Fin (2^(a+l))) (h : ¬(x.val / 2^a < D ∧ x.val % 2^a < J)) :
    (slotRow D J a l x).val = D * J + x.val := by
  unfold slotRow; rw [dite_eq_right h]

theorem slotRow_lt (x : Fin (2^(a+l))) :
    (slotRow D J a l x).val < D * J ↔ x.val / 2^a < D ∧ x.val % 2^a < J := by
  constructor
  · intro h
    by_contra n
    rw [slotRow_val' x n] at h
    omega
  · intro h
    rw [slotRow_val x h]
    exact row_lt h.1 h.2

theorem slotRow_injective : Function.Injective (slotRow D J a l) := by
  intro x y e
  have v := congrArg Fin.val e
  by_cases hx : x.val / 2^a < D ∧ x.val % 2^a < J
  · have hy : y.val / 2^a < D ∧ y.val % 2^a < J := by
      rw [← slotRow_lt, ← e, slotRow_lt]; exact hx
    rw [slotRow_val x hx, slotRow_val y hy] at v
    have m := congrArg (· % D) v
    have q := congrArg (· / D) v
    have hD : 0 < D := Nat.zero_lt_of_lt hx.1
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at m
    simp only [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hx.1, Nat.div_eq_of_lt hy.1,
      Nat.zero_add] at q
    apply Fin.ext
    rw [← Nat.div_add_mod x.val (2^a), ← Nat.div_add_mod y.val (2^a), m, q]
  · have hy : ¬(y.val / 2^a < D ∧ y.val % 2^a < J) := by
      rw [← slotRow_lt, ← e, slotRow_lt]; exact hx
    rw [slotRow_val' x hx, slotRow_val' y hy] at v
    exact Fin.ext (by omega)

theorem mem_range_slotRow (hD : D ≤ 2^l) (hJ : J ≤ 2^a) (r : Fin (D * J + 2^(a+l)))
    (hr : r.val < D * J) : r ∈ Set.range (slotRow D J a l) := by
  have D0 : 0 < D := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr
  have i : r.val % D < D := Nat.mod_lt _ D0
  have j : r.val / D < J := Nat.div_lt_of_lt_mul hr
  have lt : 2^a * (r.val % D) + r.val / D < 2^(a+l) := by
    have := Nat.mul_le_mul_left (2^a) (Nat.succ_le_of_lt (i.trans_le hD))
    rw [Nat.mul_succ, ← pow_add] at this
    omega
  have q : (2^a * (r.val % D) + r.val / D) / 2^a = r.val % D := by
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (j.trans_le hJ), Nat.add_zero]
  have m : (2^a * (r.val % D) + r.val / D) % 2^a = r.val / D := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (j.trans_le hJ)]
  refine ⟨⟨_, lt⟩, Fin.ext ?_⟩
  rw [slotRow_val _ (by simp only [q, m]; exact ⟨i, j⟩)]
  simp only [q, m]
  exact Nat.mod_add_div _ _

/-- Merge `D` interleaved runs of length `J`, for `D ≤ 2^l` and `J ≤ 2^a`. -/
def runMerger (D J a l : ℕ) : ComparatorNetwork (D * J) :=
  (bitonicRuns a l).place (slotRow D J a l) (D * J) (Nat.le_add_right _ _)

theorem runMerger_depth_le (D J a l : ℕ) :
    (runMerger D J a l).depth ≤ l * a + l * (l + 1) / 2 :=
  ((bitonicRuns a l).place_depth_le slotRow_injective _).trans (bitonicRuns_depth_le a l)

theorem runMerger_monotone (hD : D ≤ 2^l) (hJ : J ≤ 2^a) {v : Fin (D * J) → Bool}
    (hv : ∀ r s, r ≤ s → r.val % D = s.val % D → v r ≤ v s) :
    Monotone ((runMerger D J a l).exec v) := by
  refine (bitonicRuns a l).place_monotone slotRow_injective _ (mem_range_slotRow hD hJ)
    (fun v ↦ ∀ r s, r ≤ s → r.val % D = s.val % D → v r ≤ v s) (fun v hv r s rs _ ↦ hv rs)
    (fun v hv ↦ bitonicRuns_monotone a l _ fun x y xy e ↦ ?_) hv
  simp only [Function.comp]
  by_cases hy : y.val / 2^a < D ∧ y.val % 2^a < J
  · have mod : x.val % 2^a ≤ y.val % 2^a := by
      have a1 := Nat.div_add_mod x.val (2^a)
      have a2 := Nat.div_add_mod y.val (2^a)
      rw [e] at a1
      have : x.val ≤ y.val := xy
      omega
    have hx : x.val / 2^a < D ∧ x.val % 2^a < J := ⟨e ▸ hy.1, mod.trans_lt hy.2⟩
    unfold padOnes
    rw [dite_eq_left ((slotRow_lt x).mpr hx), dite_eq_left ((slotRow_lt y).mpr hy)]
    refine hv _ _ ?_ ?_
    · rw [Fin.mk_le_mk, slotRow_val x hx, slotRow_val y hy, e]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left D mod) _
    · change (slotRow D J a l x).val % D = (slotRow D J a l y).val % D
      rw [slotRow_val x hx, slotRow_val y hy, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        e]
  · have : padOnes v (D * J + 2^(a+l)) (slotRow D J a l y) = true := by
      unfold padOnes
      rw [dite_eq_right fun h ↦ hy ((slotRow_lt y).mp h)]
    rw [this]
    exact Bool.le_true _

/-- Sort `D * J` rows, for `D ≤ 2^l` and `J ≤ 2^a`. -/
def blockSorter (D J a l : ℕ) (hD : D ≤ 2^l) (hJ : J ≤ 2^a) : ComparatorNetwork (D * J) :=
  (bitonicSort (a + l)).restrictWires (D * J)
    ((Nat.mul_le_mul hD hJ).trans_eq (by rw [pow_add, Nat.mul_comm]))

theorem blockSorter_monotone (hD : D ≤ 2^l) (hJ : J ≤ 2^a) (v : Fin (D * J) → Bool) :
    Monotone ((blockSorter D J a l hD hJ).exec v) :=
  restrictWires_sorts _ _ _ (bitonicSort_sorts_bool _) Bool v

theorem blockSorter_depth_le (hD : D ≤ 2^l) (hJ : J ≤ 2^a) :
    (blockSorter D J a l hD hJ).depth ≤ (a + l) * (a + l + 1) / 2 :=
  (restrictWires_depth_le _ _ _).trans (bitonicSort_depth_le _)

end
