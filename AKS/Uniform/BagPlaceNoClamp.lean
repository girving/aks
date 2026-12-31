module
/-
  # The No-Clamp Invariant for the Placement Oracle's Spec

  `PlaceInv.noClamp` (`AKS/Bags/PlaceNoClamp.lean`) restated for the natural-number definitions
  of the oracle's spec (`AKS/Uniform/BagPlace.lean`): for every nonempty bag with nonempty child
  subtrees, up to `numStages`, the truncating recurrence `bagA`, `bagM` agrees with the integer
  one (`bagA_eq_below`, `bagM_eq_mid`), and the bag's split cuts where it assumes:
  `bagF ≤ A ≤ ⌊s/2⌋` and `bagTop ≤ Z ≤ ⌈s/2⌉` with `Z = s − A − M` (`noClamp_spec`).
-/

public import AKS.Uniform.BagPlace
public import AKS.Bags.PlaceNoClamp

@[expose] public section

namespace Uniform

namespace BagPlace

open PlaceInv

variable {p : Params} {k : ℕ}

/-- A nonempty subtree under level `l` has a nonempty level below `l`. -/
theorem hasKids_of_bagN {t l : ℕ} (h : bagN p k t (l + 1) ≠ 0) : HasKids p k t l := by
  suffices ∀ d j, k + 1 - j = d → bagN p k t j ≠ 0 → ∃ j', j ≤ j' ∧ 0 < bagCard p k t j' by
    obtain ⟨j', hj', hpos⟩ := this _ _ rfl h
    exact ⟨j', by omega, hpos⟩
  intro d
  induction d with
  | zero =>
    intro j hj hN; exact absurd (bagN_of_lt p k (by omega)) hN
  | succ d ih =>
    intro j hj hN
    rw [bagN_of_le p k (by omega)] at hN
    rcases Nat.eq_zero_or_pos (bagCard p k t j) with h0 | h0
    · obtain ⟨j', hj', hpos⟩ := ih (j + 1) (by omega) (by omega)
      exact ⟨j', by omega, hpos⟩
    · exact ⟨j, le_rfl, h0⟩

/-- The old children's fringe fits in them. -/
theorem fr_child_le (hp : PlaceOK p) (hk : 10 ≤ k) {t l : ℕ} (ht : t + 1 ≤ numStages p k)
    (hpar : (t + 1 + l) % 2 = 0) (hkids : HasKids p k (t + 1) l) :
    fr p k t (l + 1) ≤ bagCard p k t (l + 1) / 2 := by
  rcases hkids.child (by omega) hpar with h | h
  · exact (noClamp hp hk t (by omega) (l + 1) (by omega) h).1
  · simp only [half] at h; omega

theorem bagM_eq_mid (hp : PlaceOK p) (hk : 10 ≤ k) {t l : ℕ} (ht : t ≤ numStages p k)
    (hpar : (t + l) % 2 = 0) (hkids : HasKids p k t l) :
    (bagM p k t l : ℤ) = mid p k t l := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := hkids.pos; omega⟩
  have h := fr_child_le hp hk ht hpar hkids
  simp only [bagM, mid, bagTop, bagH, bagF, top, half, fr, Nat.add_sub_cancel] at h ⊢
  omega

theorem bagA_eq_below (hp : PlaceOK p) (hk : 10 ≤ k) :
    ∀ l t x, t ≤ numStages p k → (t + l) % 2 = 0 → HasKids p k t l →
      (bagA p k t l x : ℤ) = below p k t l x := by
  intro l
  induction l with
  | zero =>
    intro t x ht hpar hkids
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := hkids.pos; omega⟩
    rfl
  | succ l ih =>
    intro t x ht hpar hkids
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := hkids.pos; omega⟩
    have hP := hkids.parent
    have hpar' : (t + l) % 2 = 0 := by omega
    have hA := ih t (x / 2) (by omega) hpar' hP
    have hM := bagM_eq_mid hp hk (by omega) hpar' hP
    have hb := ((noClamp hp hk t (by omega) l hpar' hP).2 (x / 2)).piece_bounds (x % 2)
    rw [below_succ_succ]
    rw [bagA_succ, Nat.add_sub_cancel]
    unfold aStep
    unfold piece at hb ⊢
    have hF (u j : ℕ) : bagF p k u j = fr p k u j := rfl
    have hH (u j : ℕ) : bagH p k u j = half p k u j := rfl
    rw [hF, hF, hH]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] at hb ⊢
    · rw [ite_eq_right (by omega)] at hb ⊢; push_cast; omega
    · rw [ite_eq_left rfl] at hb ⊢; push_cast; omega

/-- **No-clamp invariant, spec form.** After `t ≤ numStages` stages, a bag at an active level
    (`t + l` even) with nonempty child subtrees owns `A = bagA` registers below its left child's
    subtree, `M = bagM` between, and `Z = s − A − M` above, with `bagF ≤ A ≤ ⌊s/2⌋` and
    `bagTop ≤ Z ≤ ⌈s/2⌉`: the split of stage `t` moves whole sub-intervals. -/
theorem noClamp_spec_of_par (hp : PlaceOK p) (hk : 10 ≤ k) {t l : ℕ}
    (ht : t ≤ numStages p k) (hpar : (t + l) % 2 = 0) (hN : bagN p k t (l + 1) ≠ 0) (x : ℕ) :
    bagF p k t l ≤ bagA p k t l x ∧ bagA p k t l x ≤ bagCard p k t l / 2 ∧
      bagA p k t l x + bagM p k t l ≤ bagCard p k t l ∧
      bagTop p k t l ≤ bagCard p k t l - bagA p k t l x - bagM p k t l ∧
      bagCard p k t l - bagA p k t l x - bagM p k t l ≤ bagCard p k t l - bagCard p k t l / 2 := by
  have hkids := hasKids_of_bagN hN
  have hA := bagA_eq_below hp hk l t x ht hpar hkids
  have hM := bagM_eq_mid hp hk ht hpar hkids
  have hnc := noClamp hp hk t ht l hpar hkids
  have hf := hnc.1
  obtain ⟨h1, h2, h3, h4⟩ := hnc.2 x
  unfold above top half at h3 h4
  unfold half at h2
  have hF : bagF p k t l = fr p k t l := rfl
  simp only [bagTop, bagH, hF] at hf ⊢
  omega

/-- `noClamp_spec_of_par` for nonempty bags (whose level is active). -/
theorem noClamp_spec (hp : PlaceOK p) (hk : 10 ≤ k) {t l : ℕ}
    (ht : t ≤ numStages p k) (hs : bagCard p k t l ≠ 0) (hN : bagN p k t (l + 1) ≠ 0) (x : ℕ) :
    bagF p k t l ≤ bagA p k t l x ∧ bagA p k t l x ≤ bagCard p k t l / 2 ∧
      bagA p k t l x + bagM p k t l ≤ bagCard p k t l ∧
      bagTop p k t l ≤ bagCard p k t l - bagA p k t l x - bagM p k t l ∧
      bagCard p k t l - bagA p k t l x - bagM p k t l ≤ bagCard p k t l - bagCard p k t l / 2 :=
  noClamp_spec_of_par hp hk ht (by
    by_contra h; exact hs (bagCard_odd_eq_zero p k (by omega) t l h)) hN x

end BagPlace

end Uniform
