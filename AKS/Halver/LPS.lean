module
/-
  # The Block Halver on LPS Graphs

  `LPS.blockNet_isEpsilonHalver` instantiates the block halver with the Ramanujan graphs of
  Lubotzky, Phillips and Sarnak (1988), for a rational condition on the parameters.
  `LPS.halver` fills in the sorter and the merger. For `ε = 1 / 800` it has depth at most `686` on
  `114 * J * (q + 1)` wires, for any `4142 ≤ J ≤ 8192` and prime `q % 4 = 1` other than `113`
  (`LPS.halver_800_isEpsilonHalver`, `LPS.halver_800_depth_le`). Depth does not depend on `q`.
-/

public import AKS.Graph.LPS
public import AKS.Halver.BlockHalver
public import AKS.Halver.BlockMerge
public import AKS.Halver.BlockPadHalver
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace LPS

variable {p q : ℕ}

/-- Following one edge label is a permutation of the vertices. -/
def portPerm (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime] (hpq : p ≠ q) (i : Fin (p + 1)) :
    Equiv.Perm (Fin (q + 1)) where
  toFun v := (graph hp hp4 hpq).neighbor v i
  invFun v := (graph hp hp4 hpq).neighbor v (reverse hp hp4 i)
  left_inv v := (graph hp hp4 hpq).neighbor_reversePort v i
  right_inv v := by
    have h := (graph hp hp4 hpq).neighbor_reversePort v (reverse hp hp4 i)
    change (graph hp hp4 hpq).neighbor _ (reverse hp hp4 (reverse hp hp4 i)) = v at h
    rwa [reverse_reverse] at h

theorem blockNet_isEpsilonHalver (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime]
    (hq4 : q % 4 = 1) (hpq : p ≠ q) {J : ℕ} (hJ : 0 < J)
    {sorter merger : ComparatorNetwork ((p + 1) * J)}
    (hs : ∀ v : Fin ((p + 1) * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm p.succ_pos (portPerm hp hp4 hpq))) {ε : ℚ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (T : ℕ)
    (hT : (4 * p / (p + 1) ^ 2) ^ T + 4 * ε * T * p / ((p + 1) * J) ≤ 4 * ε ^ 2) :
    IsEpsilonHalver (blockNet sorter (fun _ ↦ merger)
      (fun _ ↦ rowPerm p.succ_pos (portPerm hp hp4 hpq)) T) ε := by
  refine _root_.blockNet_isEpsilonHalver (graph hp hp4 hpq) p.succ_pos hJ (portPerm hp hp4 hpq)
    (fun _ _ ↦ rfl) hs hm (spectralGap_graph_le hp hp4 hq4 hpq) (by exact_mod_cast hε)
    (by simpa using (Rat.cast_le (K := ℝ)).mpr hε2) T ?_ (h := (p + 1) / 2 * J) ?_
  · have h := (Rat.cast_le (K := ℝ)).mpr hT
    push_cast at h ⊢
    rw [pow_mul, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    convert h using 3 <;> ring
  · rw [← Nat.mul_assoc]
    congr 1
    omega

theorem rows_le {J a l : ℕ} (hl : p + 1 ≤ 2^l) (ha : J ≤ 2^a) : (p + 1) * J ≤ 2^(a + l) :=
  (Nat.mul_le_mul hl ha).trans_eq (by rw [pow_add, Nat.mul_comm])

/-- The block halver on an LPS graph, on `(p + 1) * J * (q + 1)` wires, with `T` mergers. The
    powers `2^l` and `2^a` bound the degree `p + 1` and the run length `J`. -/
def halver (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime] (hpq : p ≠ q) (J a l T : ℕ)
    (hl : p + 1 ≤ 2^l) (ha : J ≤ 2^a) : ComparatorNetwork ((p + 1) * J * (q + 1)) :=
  blockNet (blockSorter ((p + 1) * J) (a + l) (rows_le hl ha))
    (fun _ ↦ runMerger (p + 1) ((p + 1) * J) a l)
    (fun _ ↦ rowPerm p.succ_pos (portPerm hp hp4 hpq)) T

theorem halver_depth_le (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime] (hpq : p ≠ q)
    (J a l T : ℕ) (hl : p + 1 ≤ 2^l) (ha : J ≤ 2^a) :
    (halver hp hp4 hpq J a l T hl ha).depth ≤
      (a + l) * (a + l + 1) / 2 + T * (l * a + l * (l + 1) / 2) :=
  (blockNet_depth_le_const _ _ _ T).trans (Nat.add_le_add (blockSorter_depth_le _)
    (Nat.mul_le_mul_left T (runMerger_depth_le _ _ a l)))

theorem halver_isEpsilonHalver (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime] (hq4 : q % 4 = 1)
    (hpq : p ≠ q) {J a l T : ℕ} (hJ : 0 < J) (hl : p + 1 ≤ 2^l) (ha : J ≤ 2^a) {ε : ℚ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hT : (4 * p / (p + 1) ^ 2) ^ T + 4 * ε * T * p / ((p + 1) * J) ≤ 4 * ε ^ 2) :
    IsEpsilonHalver (halver hp hp4 hpq J a l T hl ha) ε :=
  blockNet_isEpsilonHalver hp hp4 hq4 hpq hJ (blockSorter_monotone _)
    (fun _ hv ↦ runMerger_monotone hl (Nat.mul_le_mul_left _ ha) fun r s rs e ↦ hv r s rs (by
      unfold rowPerm; exact congrArg _ (Fin.ext e))) hε hε2 T hT

/-- The halver cut down to the window `[lo, lo + n)`, the rest padded: an `ε`-halver on `n` wires
    when the pad rows `lo / (q + 1)` are few. -/
theorem halver_window_isEpsilonHalver (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime]
    (hq4 : q % 4 = 1) (hpq : p ≠ q) {J a l T : ℕ} (hJ : 0 < J) (hl : p + 1 ≤ 2^l) (ha : J ≤ 2^a)
    {ε : ℚ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {lo n : ℕ} (hA : lo / (q + 1) + 1 ≤ (p + 1) * J)
    (hT : (4 * p / (p + 1) ^ 2) ^ T + 4 * ε * T * (p + 2) / ((p + 1) * J) +
      8 * ε * ((lo / (q + 1) : ℕ) + 1) / ((p + 1) * J) ≤ 4 * ε ^ 2)
    (hn : lo + n + lo = (p + 1) * J * (q + 1)) :
    IsEpsilonHalver ((halver hp hp4 hpq J a l T hl ha).window lo n) ε := by
  refine padNet_isEpsilonHalver (graph hp hp4 hpq) p.succ_pos hJ (portPerm hp hp4 hpq)
    (fun _ _ ↦ rfl) (blockSorter_monotone _)
    (fun _ hv ↦ runMerger_monotone hl (Nat.mul_le_mul_left _ ha) fun r s rs e ↦ hv r s rs (by
      unfold rowPerm; exact congrArg _ (Fin.ext e)))
    (spectralGap_graph_le hp hp4 hq4 hpq) (by exact_mod_cast hε)
    (by simpa using (Rat.cast_le (K := ℝ)).mpr hε2) T lo hA ?_ (h := (p + 1) / 2 * J) ?_ hn
  · have h := (Rat.cast_le (K := ℝ)).mpr hT
    push_cast at h ⊢
    rw [pow_mul, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    convert h using 3 <;> ring
  · rw [← Nat.mul_assoc]
    congr 1
    omega

/-! **Concrete Parameters** -/

theorem params_ok {J : ℕ} (hJ : 4142 ≤ J) :
    (4 * (113 : ℕ) / ((113 : ℕ) + 1) ^ 2 : ℚ) ^ 4 +
      4 * (1 / 800) * (4 : ℕ) * (113 : ℕ) / (((113 : ℕ) + 1) * J) ≤ 4 * (1 / 800) ^ 2 := by
  have h : (4142 : ℚ) ≤ J := by exact_mod_cast hJ
  have m : (4 * (1 / 800) * (4 : ℕ) * (113 : ℕ) / (((113 : ℕ) + 1) * J) : ℚ) ≤
      4 * (1 / 800) * (4 : ℕ) * (113 : ℕ) / (((113 : ℕ) + 1) * 4142) := by gcongr
  refine (add_le_add_right m _).trans ?_
  norm_num

theorem prime_113 : Nat.Prime 113 := by norm_num

theorem halver_800_isEpsilonHalver [Fact q.Prime] (hq4 : q % 4 = 1) (hq : 113 ≠ q) {J : ℕ}
    (hJ : 4142 ≤ J) (hJ' : J ≤ 2^13) :
    IsEpsilonHalver (halver prime_113 (by norm_num) hq J 13 7 4 (by norm_num) hJ')
      ((1 / 800 : ℚ) : ℝ) :=
  halver_isEpsilonHalver prime_113 (by norm_num) hq4 hq (by omega) _ _ (by norm_num) (by norm_num)
    (params_ok hJ)

theorem halver_800_depth_le [Fact q.Prime] (hq : 113 ≠ q) {J : ℕ} (hJ : J ≤ 2^13) :
    (halver prime_113 (by norm_num) hq J 13 7 4 (by norm_num) hJ).depth ≤ 686 :=
  halver_depth_le _ _ _ _ _ _ _ _ _

end LPS

end
