module
/-
  # The Bag Placement Oracle Is Correct

  `placeCorrect`: after `t ≤ numStages` stages, the descent `placeSpec` finds every wire's bag
  and its rank there (`PlaceCorrect`), for parameters with `PlaceOK` and `k ≥ 10`;
  `placeCorrect_seiferas` at `seiferasParams`.

  The descent follows the placement invariant (`inv_stages`): while it runs, its state is a bag
  whose subtree interval `[S b, S b + bagN t l)` holds `w` (`Good`), and each step either goes to
  the child subtree holding `w` (the invariant's child starts) or stops in one of the bag's three
  own intervals, where the rank is `SplitRank.ownRank` (`Own.card_filter_lt`). It stops within
  `k + 1` steps since levels end at `k`.
-/

public import AKS.Uniform.BagPlaceStep3

@[expose] public section

namespace Uniform

namespace BagPlace

open SplitRank SubtreeStage PlaceInv

variable {p : Params} {k t : ℕ} {S : Bag k → ℕ}

/-- The descent's own counts fit in the bag's interval. -/
theorem own_bound (hp : PlaceOK p) (hk : 10 ≤ k) (ht : t ≤ numStages p k) (b : Bag k)
    (hN : bagN p k t (b.l + 1) ≠ 0) :
    aO p k t b.l b.x + mO p k t b.l + 2 * bagN p k t (b.l + 1) ≤ bagN p k t b.l := by
  by_cases hpar : (t + b.l) % 2 = 0
  · obtain ⟨hA, hM, -⟩ := act_facts hp hk ht hpar hN b.x
    rw [hA, hM]; exact kids_bound b hp hk ht hpar hN
  · have hc := bagCard_odd_eq_zero p k (by omega) t _ hpar
    have hs := bagN_of_le p k (t := t) b.hl
    simp only [aO, mO, hc, ↓reduceIte]; omega

/-- The rank of an own register. -/
theorem rank_eq (hI : Inv p k t S) (b : Bag k) (hB : aO p k t b.l b.x + mO p k t b.l +
    2 * bagN p k t (b.l + 1) ≤ bagN p k t b.l) (w : Fin (2 ^ k))
    (hw : w ∈ (stages p k t).value.regs b) :
    (((stages p k t).value.regs b).filter (· < w)).card =
      ownRank (S b) (aO p k t b.l b.x) (mO p k t b.l) (bagN p k t (b.l + 1)) w :=
  Own.card_filter_lt hB (card_regs b) (inN_regs_iff hI b) w hw

/-- The descent's state after `j` steps: either still at level `j`, in a bag whose subtree
    holds `w` and starts at `st`, or done with `w` found at rank `w - st`. -/
def Good (t : ℕ) (S : Bag k → ℕ) (w : Fin (2 ^ k)) (j : ℕ) (s : DState) : Prop :=
  (s.done = false → s.cl = j ∧ ∃ b : Bag k, b.l = s.cl ∧ b.x = s.cx ∧ s.st = S b ∧
      S b ≤ w ∧ (w : ℕ) < S b + bagN p k t b.l) ∧
    (s.done = true → ∃ b : Bag k, b.l = s.cl ∧ b.x = s.cx ∧ w ∈ (stages p k t).value.regs b ∧
      (w : ℕ) - s.st = (((stages p k t).value.regs b).filter (· < w)).card)

theorem good_init (hI : Inv p k t S) (w : Fin (2 ^ k)) : Good (p := p) t S w 0 DState.init := by
  refine ⟨fun _ ↦ ⟨rfl, Bag.root k, rfl, rfl, hI.root.symm, ?_⟩, fun h ↦ absurd h (by decide)⟩
  have := (hI.sub (Bag.root k) w).mp ((inN_iff w).mpr (hI.all w))
  exact this

/-- Stopping in bag `b` with `w` an own register of rank `w - st`, for any description of the
    own registers as `Own`. -/
theorem good_stop (b : Bag k) {a m : ℕ}
    (hB : a + m + 2 * bagN p k t (b.l + 1) ≤ bagN p k t b.l)
    (hR : ∀ v, InN ((stages p k t).value.regs b) v ↔
      Own (S b) a m (bagN p k t (b.l + 1)) (bagN p k t b.l) v)
    (w : Fin (2 ^ k)) (j : ℕ) (s : DState) (hl : b.l = s.cl) (hx : b.x = s.cx)
    (hd : s.done = true) (hO : Own (S b) a m (bagN p k t (b.l + 1)) (bagN p k t b.l) w)
    (hr : (w : ℕ) - s.st = ownRank (S b) a m (bagN p k t (b.l + 1)) w) :
    Good (p := p) t S w j s := by
  have hw : w ∈ (stages p k t).value.regs b := (inN_iff w).mp ((hR w).mpr hO)
  refine ⟨fun h ↦ by rw [hd] at h; exact absurd h (by decide), fun _ ↦ ⟨b, hl, hx, hw, ?_⟩⟩
  rw [Own.card_filter_lt hB (card_regs b) hR w hw, hr]

/-- Going down to a child whose subtree holds `w`. -/
theorem good_down (c : Bag k) (w : Fin (2 ^ k)) (j : ℕ) (s : DState) (hd : s.done = false)
    (hj : s.cl = j + 1) (hl : c.l = s.cl) (hx : c.x = s.cx) (hst : s.st = S c)
    (h1 : S c ≤ w) (h2 : (w : ℕ) < S c + bagN p k t c.l) : Good (p := p) t S w (j + 1) s :=
  ⟨fun _ ↦ ⟨hj, c, hl, hx, hst, h1, h2⟩, fun h ↦ by rw [hd] at h; exact absurd h (by decide)⟩

/-- One step of the descent keeps it good. -/
theorem good_step (hI : Inv p k t S) (hp : PlaceOK p) (hk : 10 ≤ k) (ht : t ≤ numStages p k)
    (w : Fin (2 ^ k)) (j : ℕ) (s : DState) (hg : Good (p := p) t S w j s) :
    Good (p := p) t S w (j + 1) (descStep p k t w s) := by
  cases hd : s.done
  · obtain ⟨hcl, b, hl, hx, hst, h1, h2⟩ := hg.1 hd
    by_cases hN : bagN p k t (s.cl + 1) = 0
    · have e : descStep p k t w s = { s with done := true } := by
        simp only [descStep, hd, hN, ↓reduceIte, Bool.false_eq_true]
      rw [e]
      rw [← hl] at hN
      refine good_stop b (a := 0) (m := 0) (by omega)
        (fun v ↦ by rw [hN]; exact regs_own_nokids hI b hN v) w (j + 1) _
        hl hx rfl ?_ ?_ <;> simp only [Own, ownRank, hN] <;> (try split_ifs) <;> omega
    · have e : descStep p k t w s = descMove w (bagN p k t (s.cl + 1))
          (aO p k t s.cl s.cx) (mO p k t s.cl) s := by
        simp only [descStep, hd, hN, ↓reduceIte, Bool.false_eq_true]; rfl
      rw [e, ← hl, ← hx]
      rw [← hl] at hN
      have hbk : b.l < k := by
        by_contra hc; exact hN (bagN_of_lt p k (by omega))
      have hB := own_bound hp hk ht b hN
      have hR := inN_regs_iff hI b
      have hSL := hI.left b hbk hN
      have hSR := hI.right b hbk hN
      have hLl : (b.left hbk).l = b.l + 1 := rfl
      have hRl : (b.right hbk).l = b.l + 1 := rfl
      unfold descMove
      rw [hst]
      dsimp only
      split_ifs with c1 c2 c3 c4
      · refine good_stop b hB hR w (j + 1) _ hl hx rfl ?_ ?_ <;>
          simp only [Own, ownRank] <;> (try split_ifs) <;> omega
      · exact good_down (b.left hbk) w j _ rfl (by simp only; omega) (by simp only; omega)
          (by simp only [Bag.left]; omega) (by simp only; rw [hSL]) (by omega) (by rw [hLl]; omega)
      · refine good_stop b hB hR w (j + 1) _ hl hx rfl ?_ ?_ <;>
          simp only [Own, ownRank] <;> (try split_ifs) <;> omega
      · exact good_down (b.right hbk) w j _ rfl (by simp only; omega) (by simp only; omega)
          (by simp only [Bag.right]; omega) (by simp only; rw [hSR]; omega) (by omega) (by rw [hRl]; omega)
      · refine good_stop b hB hR w (j + 1) _ hl hx rfl ?_ ?_ <;>
          simp only [Own, ownRank] <;> (try split_ifs) <;> omega
  · have e : descStep p k t w s = s := by simp only [descStep, hd, ↓reduceIte]
    rw [e]
    exact ⟨fun h ↦ by rw [hd] at h; exact absurd h (by decide), hg.2⟩

theorem good_iter (hI : Inv p k t S) (hp : PlaceOK p) (hk : 10 ≤ k) (ht : t ≤ numStages p k)
    (w : Fin (2 ^ k)) : ∀ j, Good (p := p) t S w j ((descStep p k t w)^[j] DState.init)
  | 0 => good_init hI w
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact good_step hI hp hk ht w j _ (good_iter hI hp hk ht w j)

/-- **The placement oracle is correct**: after `t ≤ numStages` stages, `placeSpec` gives every
    wire's bag and its rank there. -/
theorem placeCorrect (hp : PlaceOK p) (hk : 10 ≤ k) (ht : t ≤ numStages p k) :
    PlaceCorrect p k t := by
  intro w
  have hg := good_iter (inv_stages hp hk t ht) hp hk ht w (k + 1)
  cases hd : ((descStep p k t w)^[k + 1] DState.init).done
  · obtain ⟨hcl, b, hl, -⟩ := hg.1 hd
    have := b.hl; omega
  · obtain ⟨b, hl, hx, hw, hr⟩ := hg.2 hd
    exact ⟨b, hw, by simp only [placeSpec, descend, hl, hx, hr]⟩

theorem placeCorrect_seiferas (hk : 10 ≤ k) {t : ℕ} (ht : t ≤ numStages seiferasParams k) :
    PlaceCorrect seiferasParams k t :=
  placeCorrect seiferasParams_placeOK hk ht

end BagPlace

end Uniform

end
