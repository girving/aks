module
/-
  # The Bag Placement Step: Children of Active Bags

  A bag at an inactive level is empty; after the stage its subtree is its old subtree plus the
  piece its (active) parent hands it, an interval starting at `nextS` (`subIv_inact`).
-/

public import AKS.Uniform.BagPlaceStep

@[expose] public section

namespace Uniform

namespace BagPlace

open SplitRank SubtreeStage PlaceInv

variable {p : Params} {k t : ℕ} {S : Bag k → ℕ}

theorem parent_l_succ (b : Bag k) (hl : b.l ≠ 0) : b.parent.l + 1 = b.l := by
  show b.l - 1 + 1 = b.l; omega

theorem fromParent_even (b : Bag k) (hl : b.l ≠ 0) (hx : b.x % 2 = 0) :
    fromParent (splitAt p k t) b = (splitAt p k t b.parent).toLeft := by
  unfold fromParent; simp only [hl, hx, ↓reduceIte]

theorem fromParent_odd (b : Bag k) (hl : b.l ≠ 0) (hx : b.x % 2 = 1) :
    fromParent (splitAt p k t) b = (splitAt p k t b.parent).toRight := by
  unfold fromParent; simp only [hl, hx, ↓reduceIte, show ¬(1 = 0) from by omega]

theorem nextS_inact (b : Bag k) (hl : b.l ≠ 0) (hpar : (t + b.l) % 2 ≠ 0) :
    nextS p k t S b = S b.parent + bagF p k t b.parent.l +
      (if b.x % 2 = 1 then bagH p k t b.parent.l + bagN p k t b.l else 0) := by
  unfold nextS; simp only [hl, hpar, ↓reduceIte]; rfl

/-- **Subtrees of inactive bags across a stage.** -/
theorem subIv_inact (hI : Inv p k t S) (hp : PlaceOK p) (hk : 10 ≤ k) (ht : t ≤ numStages p k)
    (b : Bag k) (hl : b.l ≠ 0) (hpar : (t + b.l) % 2 ≠ 0) :
    SubIv p k (t + 1) (nextS p k t S) b := by
  intro w
  have hPl := parent_l_succ b hl
  have hPk : b.parent.l < k := by have := b.hl; omega
  have hPpar : (t + b.parent.l) % 2 = 0 := by omega
  have hc0 : bagCard p k t b.l = 0 := bagCard_odd_eq_zero p k (by omega) t _ hpar
  have htoP : ¬InN (splitAt p k t b).toParent w := fun ⟨hw, hm⟩ ↦
    not_inN_of_card hc0 w ⟨hw, split_toParent_subset _ _ hm⟩
  rw [inN_subregs_succ (by omega)]
  simp only [htoP, not_false_eq_true, and_true]
  rw [nextS_inact b hl hpar, hI.sub b w]
  have hNs := bagN_succ (p := p) (by omega) t (k - b.l) b.l rfl (by omega) b.hl
  rw [hc0, splitParentCard_zero_left, Nat.add_zero] at hNs
  have hPb : b.l - 1 = b.parent.l := rfl
  rw [hPb] at hNs
  have hsP := card_regs (p := p) (t := t) b.parent
  have hcP := card_eq_bagN (p := p) (t := t) b.parent.hl
  rw [hPl] at hsP hcP
  by_cases hN : bagN p k t b.l = 0
  · have hN' : bagN p k t (b.parent.l + 1) = 0 := by rw [hPl]; exact hN
    have hO := regs_own_nokids hI b.parent hN'
    rw [hN] at hsP hcP hNs ⊢
    rcases Nat.mod_two_eq_zero_or_one b.x with hx | hx
    · rw [fromParent_even b hl hx]
      simp only [splitAt, hx, show ¬(0 = 1) from by omega, ↓reduceIte, Nat.add_zero]
      rw [Own.inN_toLeft (by omega) hsP hO]
      exact Arith.left_nokids (by simp only [bagH] at hNs; omega)
    · rw [fromParent_odd b hl hx]
      simp only [splitAt, hx, ↓reduceIte]
      rw [Own.inN_toRight (by omega) hsP hO]
      refine (Arith.right_nokids (N' := bagN p k (t + 1) b.l)
        (by simp only [bagH] at hNs; omega)).trans ?_
      simp only [bagH, hcP, Nat.add_zero, Nat.mul_zero, Nat.sub_zero]
  · have hN' : bagN p k t (b.parent.l + 1) ≠ 0 := by rw [hPl]; exact hN
    have hO := regs_own_kids hI b.parent hp hk ht hPpar hN'
    have hB := kids_bound b.parent hp hk ht hPpar hN'
    obtain ⟨hA, hM, h1, h2, h3, h4, h5⟩ := act_facts hp hk ht hPpar hN' b.parent.x
    have hs := bagN_of_le p k (t := t) b.parent.hl
    rw [hPl] at hO hB hs
    rcases Nat.mod_two_eq_zero_or_one b.x with hx | hx
    · have hS := hI.left b.parent hPk hN'
      rw [Bag.parent_left_eq b (by omega) hx hPk, hA] at hS
      rw [fromParent_even b hl hx, hS]
      simp only [splitAt, hx, show ¬(0 = 1) from by omega, ↓reduceIte, Nat.add_zero]
      rw [Own.inN_toLeft hB hsP hO]
      exact Arith.left_kids (s := bagCard p k t b.parent.l) hs h1 h2 h3 h5
        (by simp only [bagH] at hNs; omega)
    · have hS := hI.right b.parent hPk hN'
      rw [Bag.parent_right_eq b (by omega) (by omega) hPk, hA, hM, hPl] at hS
      rw [fromParent_odd b hl hx, hS]
      simp only [splitAt, hx, ↓reduceIte]
      rw [Own.inN_toRight hB hsP hO]
      refine (Arith.right_kids (s := bagCard p k t b.parent.l) (N' := bagN p k (t + 1) b.l)
        hs h1 h2 h3 h4 h5 (by simp only [bagH] at hNs; omega)).trans ?_
      simp only [bagH, Nat.add_assoc]

end BagPlace

end Uniform

end
