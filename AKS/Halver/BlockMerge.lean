module
/-
  # Merging Interleaved Runs

  The merger of the block network: the input has `R` rows, and for each `i < D` the rows
  `i, i + D, i + 2 D, ...` below `R` are ascending. The runs need not have equal length: `D`
  need not divide `R`. We pad `D` and the runs to powers of two `2^l` and `2^a`, which takes
  `R ≤ D 2^a`, lay the runs out one after another, and run the last `l` levels of bitonic sort.
  The depth is `(a + 1) + ... + (a + l)`, against `1 + ... + (a + l)` to sort from scratch.
-/

public import AKS.Bitonic.Correctness
public import AKS.Bitonic.Depth
public import AKS.Halver.BlockNet
public import AKS.Sort.Untangle

@[expose] public section

variable {D R a l : ℕ}

/-- Slot `i * 2^a + j` holds row `i + D * j` if there is one, else padding. -/
def slotRow (D R a l : ℕ) (x : Fin (2^(a+l))) : Fin (R + 2^(a+l)) :=
  if h : x.val / 2^a < D ∧ x.val / 2^a + D * (x.val % 2^a) < R then
    ⟨x.val / 2^a + D * (x.val % 2^a), Nat.lt_add_right _ h.2⟩
  else ⟨R + x.val, Nat.add_lt_add_left x.isLt _⟩

theorem slotRow_val (x : Fin (2^(a+l))) (h : x.val / 2^a < D ∧ x.val / 2^a + D * (x.val % 2^a) < R) :
    (slotRow D R a l x).val = x.val / 2^a + D * (x.val % 2^a) := by
  unfold slotRow; rw [dite_eq_left h]

theorem slotRow_val' (x : Fin (2^(a+l)))
    (h : ¬(x.val / 2^a < D ∧ x.val / 2^a + D * (x.val % 2^a) < R)) :
    (slotRow D R a l x).val = R + x.val := by
  unfold slotRow; rw [dite_eq_right h]

theorem slotRow_lt (x : Fin (2^(a+l))) :
    (slotRow D R a l x).val < R ↔ x.val / 2^a < D ∧ x.val / 2^a + D * (x.val % 2^a) < R := by
  constructor
  · intro h
    by_contra n
    rw [slotRow_val' x n] at h
    omega
  · intro h
    rw [slotRow_val x h]
    exact h.2

theorem slotRow_injective : Function.Injective (slotRow D R a l) := by
  intro x y e
  have v := congrArg Fin.val e
  by_cases hx : x.val / 2^a < D ∧ x.val / 2^a + D * (x.val % 2^a) < R
  · have hy : y.val / 2^a < D ∧ y.val / 2^a + D * (y.val % 2^a) < R := by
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
  · have hy : ¬(y.val / 2^a < D ∧ y.val / 2^a + D * (y.val % 2^a) < R) := by
      rw [← slotRow_lt, ← e, slotRow_lt]; exact hx
    rw [slotRow_val' x hx, slotRow_val' y hy] at v
    exact Fin.ext (by omega)

theorem mem_range_slotRow (hD : D ≤ 2^l) (hR : R ≤ D * 2^a) (r : Fin (R + 2^(a+l)))
    (hr : r.val < R) : r ∈ Set.range (slotRow D R a l) := by
  have D0 : 0 < D := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hR; omega
  have i : r.val % D < D := Nat.mod_lt _ D0
  have j : r.val / D < 2^a := Nat.div_lt_of_lt_mul (hr.trans_le hR)
  have lt : 2^a * (r.val % D) + r.val / D < 2^(a+l) := by
    have := Nat.mul_le_mul_left (2^a) (Nat.succ_le_of_lt (i.trans_le hD))
    rw [Nat.mul_succ, ← pow_add] at this
    omega
  have q : (2^a * (r.val % D) + r.val / D) / 2^a = r.val % D := by
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt j, Nat.add_zero]
  have m : (2^a * (r.val % D) + r.val / D) % 2^a = r.val / D := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j]
  have e : r.val % D + D * (r.val / D) = r.val := Nat.mod_add_div _ _
  refine ⟨⟨_, lt⟩, Fin.ext ?_⟩
  rw [slotRow_val _ (by simp only [q, m]; exact ⟨i, by rw [e]; exact hr⟩)]
  simp only [q, m]
  exact e

/-- Merge the `D` interleaved runs of `R` rows, for `D ≤ 2^l` and `R ≤ D 2^a`. -/
def runMerger (D R a l : ℕ) : ComparatorNetwork R :=
  (bitonicRuns a l).place (slotRow D R a l) R (Nat.le_add_right _ _)

theorem runMerger_depth_le (D R a l : ℕ) :
    (runMerger D R a l).depth ≤ l * a + l * (l + 1) / 2 :=
  ((bitonicRuns a l).place_depth_le slotRow_injective _).trans (bitonicRuns_depth_le a l)

theorem runMerger_monotone (hD : D ≤ 2^l) (hR : R ≤ D * 2^a) {v : Fin R → Bool}
    (hv : ∀ r s, r ≤ s → r.val % D = s.val % D → v r ≤ v s) :
    Monotone ((runMerger D R a l).exec v) := by
  refine (bitonicRuns a l).place_monotone slotRow_injective _ (mem_range_slotRow hD hR)
    (fun v ↦ ∀ r s, r ≤ s → r.val % D = s.val % D → v r ≤ v s) (fun v hv r s rs _ ↦ hv rs)
    (fun v hv ↦ bitonicRuns_monotone a l _ fun x y xy e ↦ ?_) hv
  simp only [Function.comp]
  by_cases hy : y.val / 2^a < D ∧ y.val / 2^a + D * (y.val % 2^a) < R
  · have mod : x.val % 2^a ≤ y.val % 2^a := by
      have a1 := Nat.div_add_mod x.val (2^a)
      have a2 := Nat.div_add_mod y.val (2^a)
      rw [e] at a1
      have : x.val ≤ y.val := xy
      omega
    have hx : x.val / 2^a < D ∧ x.val / 2^a + D * (x.val % 2^a) < R :=
      ⟨e ▸ hy.1, by rw [e]; exact lt_of_le_of_lt (Nat.add_le_add_left
        (Nat.mul_le_mul_left D mod) _) hy.2⟩
    unfold padOnes
    rw [dite_eq_left ((slotRow_lt x).mpr hx), dite_eq_left ((slotRow_lt y).mpr hy)]
    refine hv _ _ ?_ ?_
    · rw [Fin.mk_le_mk, slotRow_val x hx, slotRow_val y hy, e]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left D mod) _
    · change (slotRow D R a l x).val % D = (slotRow D R a l y).val % D
      rw [slotRow_val x hx, slotRow_val y hy, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        e]
  · have : padOnes v (R + 2^(a+l)) (slotRow D R a l y) = true := by
      unfold padOnes
      rw [dite_eq_right fun h ↦ hy ((slotRow_lt y).mp h)]
    rw [this]
    exact Bool.le_true _

/-- Sort `R ≤ 2^c` rows. -/
def blockSorter (R c : ℕ) (hR : R ≤ 2^c) : ComparatorNetwork R :=
  (bitonicSort c).restrictWires R hR

theorem blockSorter_monotone {c : ℕ} (hR : R ≤ 2^c) (v : Fin R → Bool) :
    Monotone ((blockSorter R c hR).exec v) :=
  restrictWires_sorts _ _ _ (bitonicSort_sorts_bool _) Bool v

theorem blockSorter_depth_le {c : ℕ} (hR : R ≤ 2^c) :
    (blockSorter R c hR).depth ≤ c * (c + 1) / 2 :=
  (restrictWires_depth_le _ _ _).trans (bitonicSort_depth_le _)

end
