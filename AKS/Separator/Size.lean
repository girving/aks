module
/-
  # Separator Size

  `separatorNet_size_le`: the separator on `2 m` wires has at most `4 m d` comparators, where `d`
  is the depth of its halvers. One halver covers all wires, and level `i` covers `2 ⌈m / 2^i⌉`
  wires with halvers of depth `d`, so it has at most `⌈m / 2^i⌉ d` comparators. Summed over the
  levels that run, these are at most `3 m d` (`sum_sepHalf_le`). Below `sepSmall γ L` the
  separator is a sorting network of depth at most `sortDepth (2 sepSmall γ L)`.
-/

public import AKS.Separator.General
public import AKS.Sort.Depth

@[expose] public section

/-- `⌈m / 2^i⌉` summed over the levels `i < L` where it is at least `2`. -/
def sepHalfSum (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => sepHalfSum m L + if 2 ≤ sepHalf m L then sepHalf m L else 0

theorem sepHalfSum_succ' (m L : ℕ) :
    sepHalfSum m (L + 1) = (if 2 ≤ m then m else 0) + sepHalfSum ((m + 1) / 2) L := by
  induction L with
  | zero => show 0 + _ = _ + 0; rw [zero_add, add_zero]; rfl
  | succ L ih =>
    rw [sepHalfSum, ih, sepHalfSum, sepHalf_succ']
    ring

theorem sepHalfSum_le (m L : ℕ) : sepHalfSum m L ≤ 3 * m := by
  induction L generalizing m with
  | zero => simp [sepHalfSum]
  | succ L ih =>
    rw [sepHalfSum_succ']
    have := ih ((m + 1) / 2)
    by_cases h : 2 ≤ m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; omega

/-- A level has at most `⌈m / 2^i⌉ d` comparators, and none unless `⌈m / 2^i⌉ ≥ 2`. -/
theorem sepLevel_size_le {m d : ℕ} {net : (s : ℕ) → ComparatorNetwork (2 * s)}
    (hd : ∀ s, (net s).depth ≤ d) (T i : ℕ) :
    (sepLevel (m := m) net T i).size ≤ if 2 ≤ sepHalf m i then sepHalf m i * d else 0 := by
  unfold sepLevel
  by_cases h : sepBound m T (i + 1) < sepBound m T i ∧ sepBound m T i ≤ m
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have hT := le_sepBound m T (i + 1)
    have hc := sepHalf_succ m i
    have hs := le_max_right T (sepHalf m (i + 1))
    have hℓ : sepBound m T i = sepHalf m i := by
      unfold sepBound at h ⊢; omega
    have h2 : 2 ≤ sepHalf m i := by
      unfold sepBound at h hs; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ← hℓ]
    have hw : ∀ lo (hlo : lo + sepBound m T i ≤ 2 * sepBound m T (i + 1)),
        2 * ((net (sepBound m T (i + 1))).window lo (sepBound m T i)).size ≤
          sepBound m T i * d := fun lo hlo ↦
      (size_le_half_n_mul_depth _).trans (Nat.mul_le_mul_left _
        ((window_depth_le hlo _).trans (hd _)))
    have h2s := sepBound_le_two_mul m T i
    have ha := hw 0 (by omega)
    have hb := hw (2 * sepBound m T (i + 1) - sepBound m T i) (by omega)
    have e1 := ComparatorNetwork.shiftEmbed_size
      ((net (sepBound m T (i + 1))).window 0 (sepBound m T i)) (2 * m) 0 (by omega)
    have e2 := ComparatorNetwork.shiftEmbed_size
      ((net (sepBound m T (i + 1))).window (2 * sepBound m T (i + 1) - sepBound m T i)
        (sepBound m T i)) (2 * m) (2 * m - sepBound m T i) (by omega)
    simp only [ComparatorNetwork.size] at e1 e2 ha hb ⊢
    rw [List.length_append, e1, e2]
    omega
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    simp [ComparatorNetwork.size]

theorem sepChain_size_le {m d : ℕ} {net : (s : ℕ) → ComparatorNetwork (2 * s)}
    (hd : ∀ s, (net s).depth ≤ d) (T L : ℕ) :
    (sepChain (m := m) net T L).size ≤ m * d + sepHalfSum m L * d := by
  have h0 : (net m).size ≤ m * d := by
    have := (size_le_half_n_mul_depth (net m)).trans (Nat.mul_le_mul_left _ (hd m))
    nlinarith
  have hl : ((List.range L).flatMap fun i ↦ (sepLevel (m := m) net T i).comparators).length ≤
      sepHalfSum m L * d := by
    induction L with
    | zero => simp [sepHalfSum]
    | succ L ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, sepHalfSum]
      have := sepLevel_size_le (m := m) hd T L
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp only [ComparatorNetwork.size] at this
      by_cases h : 2 ≤ sepHalf m L
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at this ⊢; nlinarith
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at this ⊢; rw [add_zero]; omega
  simp only [sepChain, ComparatorNetwork.size, List.length_append] at h0 ⊢
  omega

/-- Per wire pair, the separator has at most this many comparators. -/
def separatorSizeFactor (γ ε : ℚ) (L : ℕ) (hε : 0 < ε) : ℕ :=
  max (4 * (sepHalvers ε L hε).depth) (sortDepth (2 * sepSmall γ L))

theorem separatorNet_size_le {γ γₑ ε : ℚ} {L : ℕ} (hε : 0 < ε) (hγ : γ ≤ γₑ)
    (hc : 1 < 2 ^ (L + 1) * γ) (m : ℕ) :
    (separatorNet γₑ ε L hε m).size ≤ m * separatorSizeFactor γ ε L hε := by
  unfold separatorNet separatorSizeFactor
  by_cases h : sepHalf m L ≤ ⌊γₑ * ↑(2 * m)⌋₊
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have := sepChain_size_le (m := m) (sepHalvers ε L hε).depth_le ⌊γₑ * ↑(2 * m)⌋₊ L
    have h3 := sepHalfSum_le m L
    have h4 := le_max_left (4 * (sepHalvers ε L hε).depth) (sortDepth (2 * sepSmall γ L))
    nlinarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hm : m < sepSmall γ L := by
      by_contra h'; exact h (sepHalf_le_floor hγ hc (not_lt.mp h'))
    have hd := (bitonicNetwork_depth_le_triangle (2 * m)).trans
      ((sortDepth_mono (by omega : 2 * m ≤ 2 * sepSmall γ L)).trans
        (le_max_right (4 * (sepHalvers ε L hε).depth) _))
    have := (size_le_half_n_mul_depth (bitonicNetwork (2 * m))).trans
      (Nat.mul_le_mul_left (2 * m) hd)
    nlinarith

end
