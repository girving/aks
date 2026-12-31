module
/-
  # The Run Merger's Partner in Arithmetic

  `mergerPartnerVal`: the partner of row `w` at layer `τ` of `mergerLayered`, encoded, using only
  `posVal`, `stateBit`, the bitonic partner and a binary search (`mergerPartnerVal_eq`).
  - layer `τ` of the merger is layer `tri a + τ` of bitonic sort on `2^(a + l)` slots, so the
    slot across from `u` is `bitonicPartnerVal (a + l) u (tri a + τ) - 1`;
  - the label at slot `s` is found by binary search over thresholds `t < R`, since
    `stateBit t s` says that label exceeds `t` (`labelVal_eq`).
-/

public import AKS.Uniform.RunsPartner

@[expose] public section

namespace Uniform

/-! **Binary search** -/

/-- One step on `(lo, hi)`: halve the range by testing its midpoint. -/
def bsStep (f : ℕ → Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 < p.2 then
    if f ((p.1 + p.2) / 2) then ((p.1 + p.2) / 2 + 1, p.2) else (p.1, (p.1 + p.2) / 2)
  else p

/-- If `f t` says `t < L` on `[lo, hi)` and `lo ≤ L ≤ hi`, the search keeps `L` in range and
    halves the range each step. -/
theorem bs_iter (f : ℕ → Bool) {L lo hi : ℕ} (hlo : lo ≤ L) (hL : L ≤ hi)
    (hf : ∀ t, lo ≤ t → t < hi → (f t = true ↔ t < L)) :
    ∀ k, lo ≤ ((bsStep f)^[k] (lo, hi)).1 ∧ ((bsStep f)^[k] (lo, hi)).1 ≤ L ∧
      L ≤ ((bsStep f)^[k] (lo, hi)).2 ∧ ((bsStep f)^[k] (lo, hi)).2 ≤ hi ∧
      (((bsStep f)^[k] (lo, hi)).2 - ((bsStep f)^[k] (lo, hi)).1) * 2 ^ k ≤ hi - lo
  | 0 => by simp; omega
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := bs_iter f hlo hL hf k
    rw [Function.iterate_succ_apply']
    set p := (bsStep f)^[k] (lo, hi)
    unfold bsStep
    rw [pow_succ]
    by_cases hp : p.1 < p.2
    · have hm := hf ((p.1 + p.2) / 2) (by omega) (by omega)
      by_cases hfm : f ((p.1 + p.2) / 2) = true
      · have : (p.1 + p.2) / 2 < L := hm.mp hfm
        simp only [hp, hfm, ↓reduceIte]
        refine ⟨by omega, by omega, h3, h4, ?_⟩
        have : (p.2 - ((p.1 + p.2) / 2 + 1)) * 2 ≤ p.2 - p.1 := by omega
        calc (p.2 - ((p.1 + p.2) / 2 + 1)) * (2 ^ k * 2) = (p.2 - ((p.1 + p.2) / 2 + 1)) * 2 * 2 ^ k := by ring
          _ ≤ (p.2 - p.1) * 2 ^ k := Nat.mul_le_mul_right _ this
          _ ≤ hi - lo := h5
      · have : ¬ (p.1 + p.2) / 2 < L := fun h ↦ hfm (hm.mpr h)
        simp only [hp, hfm, Bool.false_eq_true, ↓reduceIte]
        refine ⟨h1, h2, by omega, by omega, ?_⟩
        have : ((p.1 + p.2) / 2 - p.1) * 2 ≤ p.2 - p.1 := by omega
        calc ((p.1 + p.2) / 2 - p.1) * (2 ^ k * 2) = ((p.1 + p.2) / 2 - p.1) * 2 * 2 ^ k := by ring
          _ ≤ (p.2 - p.1) * 2 ^ k := Nat.mul_le_mul_right _ this
          _ ≤ hi - lo := h5
    · simp only [hp, ↓reduceIte]
      refine ⟨h1, h2, h3, h4, ?_⟩
      have : p.2 - p.1 = 0 := by omega
      rw [this]; simp

/-- After `size R` steps from `(0, R)` the search has found `L`. -/
theorem bs_find (f : ℕ → Bool) {L R : ℕ} (hL : L ≤ R) (hf : ∀ t, t < R → (f t = true ↔ t < L)) :
    ((bsStep f)^[R.size] (0, R)).1 = L := by
  obtain ⟨-, h2, h3, -, h5⟩ := bs_iter f (Nat.zero_le L) hL (fun t _ ht ↦ hf t ht) R.size
  have hR : R < 2 ^ R.size := Nat.lt_size_self R
  have : ((bsStep f)^[R.size] (0, R)).2 - ((bsStep f)^[R.size] (0, R)).1 = 0 := by
    by_contra h
    have : 2 ^ R.size ≤ (((bsStep f)^[R.size] (0, R)).2 - ((bsStep f)^[R.size] (0, R)).1) * 2 ^ R.size :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  omega

/-! **The label at a slot** -/

variable {D R a l : ℕ}

/-- The label at slot `s` after `τ` layers, encoded as a row: `label + 1`, or `0` for padding. -/
def labelVal (D R a l τ s : ℕ) : ℕ :=
  if ((bsStep fun t ↦ stateBit D t a l τ s)^[R.size] (0, R)).1 < R then
    ((bsStep fun t ↦ stateBit D t a l τ s)^[R.size] (0, R)).1 + 1
  else 0

theorem labelVal_eq (hR : R ≤ D * 2 ^ a) {τ : ℕ} (hτ : τ < (runsMasks a l).length)
    (s : Fin (2 ^ (a + l))) :
    labelVal D R a l τ s.val = encodeWire (belowPartner R (mergerPlace D R a l τ s)) := by
  have key := bs_find (fun t ↦ stateBit D t a l τ s.val)
    (L := min (mergerPlace D R a l τ s).val R) (min_le_right _ _) fun t ht ↦ by
      rw [← mergerPlace_gt hR ht hτ s, decide_eq_true_iff]; omega
  unfold labelVal belowPartner
  rw [key]
  by_cases h : (mergerPlace D R a l τ s).val < R
  · rw [min_eq_left h.le]; simp [h, encodeWire]
  · rw [min_eq_right (by omega)]; simp [h, encodeWire]

/-! **The slot across** -/

theorem bitonicPartnerVal_runs {τ : ℕ} (hτ : τ < (runsMasks a l).length) (u : Fin (2 ^ (a + l))) :
    bitonicPartnerVal (a + l) u.val (tri a + τ) = (u.val ^^^ mergeMask a l τ) + 1 := by
  rw [bitonicPartnerVal_eq]
  have hm : 0 < mergeMask a l τ ∧ mergeMask a l τ < 2 ^ (a + l) :=
    ⟨mergeMask_pos a l τ, mergeMask_lt hτ⟩
  have e : (sortMasks (a + l))[tri a + τ]? = some (mergeMask a l τ) := by
    rw [sortMasks_add, List.getElem?_append_right (by rw [length_sortMasks_tri]; omega),
      length_sortMasks_tri, Nat.add_sub_cancel_left, getElem?_runsMasks hτ]
  simp only [Layered.partner, bitonicLayered, List.getElem?_map, e, Option.map_some,
    Option.bind_some, Layer.xor_partner_of hm, encodeWire]

/-! **The partner** -/

/-- The partner of row `w` at layer `τ` of the run merger, encoded. -/
def mergerPartnerVal (D R a l w τ : ℕ) : ℕ :=
  if τ < tri (a + l) - tri a then
    labelVal D R a l τ (bitonicPartnerVal (a + l) (posVal D a l w τ) (tri a + τ) - 1)
  else 0

theorem mergerPartnerVal_eq (hD : D ≤ 2 ^ l) (hR : R ≤ D * 2 ^ a) (w : Fin R) (τ : ℕ) :
    mergerPartnerVal D R a l w.val τ = encodeWire ((mergerLayered D R a l).partner τ w) := by
  rw [mergerLayered_partner_eq hD hR, mergerPartnerVal, ← length_runsMasks]
  split_ifs with hτ
  · obtain ⟨hu, -⟩ := mergerPlace_posVal hD hR w.isLt τ hτ.le
    rw [bitonicPartnerVal_runs hτ ⟨_, hu⟩, Nat.add_sub_cancel]
    exact labelVal_eq hR hτ ⟨posVal D a l w τ ^^^ mergeMask a l τ,
      Nat.xor_lt_two_pow hu (mergeMask_lt hτ)⟩
  · rfl

end Uniform

end
