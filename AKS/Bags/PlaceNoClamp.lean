module
/-
  # The No-Clamp Invariant of the Bag Placement

  `docs/bag-placement.md`: the recurrence for a bag's own registers below and between its
  children's subtrees (`PlaceInv.below`, `PlaceInv.mid`) describes the real placement as long as
  every split cuts where the recurrence assumes (`PlaceInv.NoClamp`). This file proves that it
  always does, for every active bag with nonempty child subtrees at every stage up to
  `numStages`, for parameters with `PlaceOK` (`seiferasParams` has it).

  The proof is an induction on the stage. A bag `B` at stage `t + 1` gets a piece of its parent
  `P`'s split, and its old children `C`'s fringes. No clamping at `P` puts the part `a` of `B`'s
  piece below `B`'s old subtree in `[0, h_P]`; the conditions at `B` then need only
  `⌈h_P / 2⌉ ≤ f_C` and `f_B ≤ f_C`, both size comparisons:
  - `f_C ≥ 2 f_B`, since `cap(C) = (A/ν) cap(B)` and `A ≥ 2ν` (`two_fr_le`);
  - `s_P ≤ 3 f_C + 2`, since `s_P ≤ cap(P)` (`bagCard_le_capacity`) and
    `f_C = ⌊γ A² cap(P)⌋` with `3γA² ≥ 1` (`bagCard_le_three_fr`).
  The single case these miss, `f_C = 0` with `h_P = 1`, has `a = 0` exactly: there `P`'s own
  grandparent piece and its old children's bottom fringes are empty, so `P` owns nothing below
  its left child's subtree (`piece_eq_zero`).
  Checked on the tables for `k ≤ 23` by `rust/bag-noclamp.rs`.

  Main theorem: `PlaceInv.noClamp`.
-/

public import AKS.Bags.PlaceTables

@[expose] public section

namespace PlaceInv

/-- The parameter conditions the no-clamp proof uses. -/
def PlaceOK (p : Params) : Prop :=
  1 ≤ 3 * p.γ * p.A ^ 2 ∧ 1 ≤ 2 * p.γ * p.ν * p.A ^ 3 ∧ 1 ≤ p.ν * p.A ∧ 2 * p.ν ≤ p.A

theorem seiferasParams_placeOK : PlaceOK seiferasParams := by
  unfold PlaceOK seiferasParams; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

variable {p : Params} {k : ℕ}

/-! **Capacity comparisons** -/

theorem fr_interior {t l : ℕ} (hl0 : l ≠ 0) (hlk : l + 2 ≤ k) :
    fr p k t l = ⌊p.γ * capacity p k t l⌋₊ := by
  simp only [fr, fringe, hl0, show ¬(k ≤ l + 1) from by omega, ite_false]

/-- The old children's fringe is at least twice the bag's: `cap(C) = (A/ν) cap(B)`. -/
theorem two_fr_le (hp : PlaceOK p) (t l : ℕ) (hl : l + 4 ≤ k) :
    2 * fr p k (t + 1) (l + 1) ≤ fr p k t (l + 2) := by
  rw [fr_interior (by omega) (by omega), fr_interior (by omega) (by omega)]
  apply Nat.le_floor
  have hc := capacity_nonneg p k t (l + 1)
  have hγ := p.hγ_pos.le
  have h1 := Nat.floor_le (mul_nonneg hγ (capacity_nonneg p k (t + 1) (l + 1)))
  rw [capacity_stage_succ] at h1 ⊢
  rw [show l + 2 = l + 1 + 1 from rfl, capacity_succ p k t (l + 1)]
  push_cast
  have h2 : 0 ≤ p.γ * capacity p k t (l + 1) * (p.A - 2 * p.ν) :=
    mul_nonneg (mul_nonneg hγ hc) (by linarith [hp.2.2.2])
  nlinarith

/-- The parent's size against the old children's fringe: `s_P ≤ cap(P)` and
    `f_C = ⌊γ A² cap(P)⌋` with `3 γ A² ≥ 1`. -/
theorem bagCard_le_three_fr (hp : PlaceOK p) (hk : 10 ≤ k) {t : ℕ}
    (ht : t ≤ numStages p k) (l : ℕ) (hl : l + 4 ≤ k) :
    bagCard p k t l ≤ 3 * fr p k t (l + 2) + 2 := by
  have hs := bagCard_le_capacity p k hk t (numStages_hfl p k hk t ht) l
  rw [fr_interior (by omega) (by omega)]
  have hlt := Nat.lt_floor_add_one (p.γ * capacity p k t (l + 2))
  rw [show l + 2 = l + 1 + 1 from rfl, capacity_succ, capacity_succ] at hlt ⊢
  have hγ := p.hγ_pos.le
  have hc := capacity_nonneg p k t l
  have h1 : 0 ≤ (3 * p.γ * p.A ^ 2 - 1) * (bagCard p k t l : ℚ) :=
    mul_nonneg (by linarith [hp.1]) (by positivity)
  have h2 : 0 ≤ 3 * p.γ * p.A ^ 2 * (capacity p k t l - bagCard p k t l) :=
    mul_nonneg (by positivity) (by linarith)
  have h3 : (bagCard p k t l : ℚ) < 3 * (⌊p.γ * (p.A * (p.A * capacity p k t l))⌋₊ + 1) := by
    nlinarith
  have h4 : bagCard p k t l < 3 * (⌊p.γ * (p.A * (p.A * capacity p k t l))⌋₊ + 1) := by
    exact_mod_cast h3
  omega

theorem gamma_cap_lt_one {t l : ℕ} (hl : l + 4 ≤ k) (h : fr p k t (l + 2) = 0) :
    p.γ * capacity p k t (l + 2) < 1 := by
  rw [fr_interior (by omega) (by omega)] at h
  exact Nat.floor_eq_zero.mp h

/-- With `f_C = 0`, the bag's own old children have fringe `0` too (`ν A ≥ 1`). -/
theorem fr_old_eq_zero (hp : PlaceOK p) {t l : ℕ} (hl : l + 4 ≤ k)
    (h : fr p k (t + 1) (l + 2) = 0) : fr p k t (l + 1) = 0 := by
  have h1 := gamma_cap_lt_one hl h
  rw [fr_interior (by omega) (by omega)]
  apply Nat.floor_eq_zero.mpr
  rw [capacity_stage_succ, show l + 2 = l + 1 + 1 from rfl, capacity_succ] at h1
  have hc := capacity_nonneg p k t (l + 1)
  have h2 : 0 ≤ p.γ * capacity p k t (l + 1) * (p.ν * p.A - 1) :=
    mul_nonneg (mul_nonneg p.hγ_pos.le hc) (by linarith [hp.2.2.1])
  nlinarith

/-- With `f_C = 0`, the grandparent holds at most one register (`2 γ ν A³ ≥ 1`). -/
theorem bagCard_gp_le_one (hp : PlaceOK p) (hk : 10 ≤ k) {t l : ℕ}
    (ht : t ≤ numStages p k) (hl : l + 5 ≤ k)
    (h : fr p k (t + 1) (l + 3) = 0) : bagCard p k t l ≤ 1 := by
  have h1 := gamma_cap_lt_one (t := t + 1) (l := l + 1) (by omega) h
  have hs := bagCard_le_capacity p k hk t (numStages_hfl p k hk t ht) l
  rw [capacity_stage_succ, show l + 1 + 2 = l + 1 + 1 + 1 from rfl, capacity_succ,
    capacity_succ, capacity_succ] at h1
  have hc := capacity_nonneg p k t l
  have h2 : 0 ≤ (2 * p.γ * p.ν * p.A ^ 3 - 1) * (bagCard p k t l : ℚ) :=
    mul_nonneg (by linarith [hp.2.1]) (by positivity)
  have h3 : 0 ≤ 2 * p.γ * p.ν * p.A ^ 3 * (capacity p k t l - bagCard p k t l) :=
    mul_nonneg (by have := p.hγ_pos; have := p.hν_pos; have := p.hA; positivity) (by linarith)
  have h4 : (bagCard p k t l : ℚ) < 2 := by nlinarith
  have h5 : bagCard p k t l < 2 := by exact_mod_cast h4
  omega

/-! **The exact small case** -/

/-- With `f_C = 0` and a parent piece of size one, the piece lies above the old subtree: the
    parent owns nothing below its left child's subtree and one register between the two. -/
theorem piece_eq_zero (hp : PlaceOK p) (hk : 10 ≤ k) {t l y : ℕ} (b : ℕ)
    (ht : t + 1 ≤ numStages p k) (hl : l + 4 ≤ k)
    (hfC : fr p k (t + 1) (l + 2) = 0) (hh : half p k (t + 1) l = 1)
    (hP : NoClamp p k (t + 1) l y)
    (hGP : ∀ l', l = l' + 1 → NoClamp p k t l' (y / 2)) :
    piece p k (t + 1) l y b = 0 := by
  have hc : fr p k t (l + 1) = 0 := fr_old_eq_zero hp hl hfC
  have hsP : bagCard p k (t + 1) l =
      2 * splitParentCard (bagCard p k t (l + 1)) (fr p k t (l + 1)) := by
    rcases l with _ | l'
    · exact bagCard_succ_zero t (by omega)
    · have h1 := bagCard_succ_succ (p := p) (k := k) t l' (by omega)
      have h2 := bagCard_gp_le_one hp hk (l := l') (by omega : t ≤ numStages p k) (by omega) hfC
      have h3 : half p k t l' = 0 := by simp only [half]; omega
      rw [h1, h3, Nat.zero_add]
  have hA : below p k (t + 1) l y = 0 := by
    rcases l with _ | l'
    · show (fr p k t 1 : ℤ) = 0
      exact_mod_cast hc
    · rw [below_succ_succ]
      have h1 := (hGP l' rfl).piece_bounds (y % 2)
      have h2 := bagCard_gp_le_one hp hk (l := l') (by omega : t ≤ numStages p k) (by omega) hfC
      have h3 : half p k t l' = 0 := by simp only [half]; omega
      have h4 : fr p k t (l' + 2) = 0 := hc
      rw [h3] at h1; rw [h4]; push_cast; omega
  have hM : mid p k (t + 1) l = top p k t (l + 1) + fr p k t (l + 1) := rfl
  obtain ⟨h1, -, -, -⟩ := hP
  unfold piece
  rw [hA, hM]
  unfold top
  simp only [half, splitParentCard] at hh hsP ⊢
  split <;> omega

/-! **The induction** -/

/-- **No-clamp invariant.** Up to `numStages`, at every active level (`t + l` even) with
    nonempty child subtrees, the fringe fits in the bag and every bag's split cuts where the
    placement recurrence assumes. -/
theorem noClamp (hp : PlaceOK p) (hk : 10 ≤ k) :
    ∀ t, t ≤ numStages p k → ∀ l, (t + l) % 2 = 0 → HasKids p k t l →
      fr p k t l ≤ bagCard p k t l / 2 ∧ ∀ x, NoClamp p k t l x := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht l hpar hkids
  have hl3 := hkids.level_le (by omega) hpar
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := hkids.pos; omega⟩
  -- the old children's fringe fits in them
  have hfrC : fr p k t (l + 1) ≤ bagCard p k t (l + 1) / 2 := by
    rcases hkids.child (by omega) hpar with h | h
    · exact (ih t (by omega) (by omega) (l + 1) (by omega) h).1
    · simp only [half] at h; omega
  rcases l with _ | l
  · -- the root
    have hs := bagCard_succ_zero (p := p) (k := k) t (by omega)
    have hfrC1 : fr p k t 1 ≤ bagCard p k t 1 / 2 := hfrC
    have hf0 : fr p k (t + 1) 0 = 0 := by simp only [fr, fringe, ite_true]
    have hA (x : ℕ) : below p k (t + 1) 0 x = fr p k t 1 := rfl
    have hM : mid p k (t + 1) 0 = top p k t 1 + fr p k t 1 := rfl
    refine ⟨by omega, fun x ↦ ?_⟩
    unfold NoClamp above top half
    rw [hA, hM, hf0]
    unfold top half
    simp only [splitParentCard] at hs
    omega
  · -- below the root: the parent's piece and the old children's fringes
    have hP := ih t (by omega) (by omega) l (by omega) hkids.parent
    have hs := bagCard_succ_succ (p := p) (k := k) t l (by omega)
    have hK1 := two_fr_le hp t l (by omega)
    have hK2 := bagCard_le_three_fr hp hk (by omega : t ≤ numStages p k) l (by omega)
    have hfrC' : fr p k t (l + 2) ≤ bagCard p k t (l + 2) / 2 := hfrC
    have hM : mid p k (t + 1) (l + 1) = top p k t (l + 2) + fr p k t (l + 2) := rfl
    refine ⟨by simp only [splitParentCard] at hs; omega, fun x ↦ ?_⟩
    have ha := (hP.2 (x / 2)).piece_bounds (x % 2)
    have hbad : fr p k t (l + 2) = 0 → half p k t l = 1 →
        piece p k t l (x / 2) (x % 2) = 0 := by
      intro h1 h2
      have htp := hkids.parent.pos
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      refine piece_eq_zero hp hk _ (by omega) (by omega) h1 h2 (hP.2 _) ?_
      rintro l' rfl
      exact (ih t' (by omega) (by omega) l' (by omega) hkids.parent.parent).2 _
    unfold NoClamp above
    rw [below_succ_succ, hM]
    unfold top half at *
    simp only [splitParentCard] at hs
    omega

end PlaceInv
