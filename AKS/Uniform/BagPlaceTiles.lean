module
/-
  # The Final Placement Tiles the Wires

  After `numStages` stages the levels above `k − 3` are empty (`ancestor_bags_empty`), so by the
  placement invariant (`inv_stages`) the subtrees at level `j ≤ k − 3` are the consecutive
  blocks of `2^(k − j)` wires, in order (`subStart_eq_mul`). At level `k − 3`: the subtree of
  bag `x` is the block of wires `w` with `w / 8 = x` (`finishTiles`), the hypothesis
  `FinishTiles` of the uniform finishing sort (`AKS/Uniform/FinishEquiv.lean`).
-/

public import AKS.Uniform.BagPlaceCorrect
public import AKS.Bags.Sorts

@[expose] public section

namespace Uniform

namespace BagPlace

open SplitRank SubtreeStage PlaceInv

variable {p : Params} {k : ℕ}

theorem bagN_root (hk : 2 ≤ k) : ∀ t, bagN p k t 0 = 2 ^ k
  | 0 => bagN_zero_zero
  | t + 1 => by rw [bagN_succ_zero hk, bagN_root hk t]

/-- After `numStages` stages, the levels above `k − 3` are empty. -/
theorem bagCard_final_eq_zero (hk : 10 ≤ k) {j : ℕ} (hj : j < k - 3) :
    bagCard p k (numStages p k) j = 0 := by
  have h := ancestor_bags_empty p k hk _ le_rfl (numStages_hconv_clc p k)
    ⟨j, 0, by omega, Nat.two_pow_pos j⟩ hj
  rw [← bagCard_eq_card p k _ ⟨j, 0, by omega, Nat.two_pow_pos j⟩, h]
  rfl

/-- After `numStages` stages, the subtree of bag `(j, x)`, `j ≤ k − 3`, starts at
    `x · 2^(k − j)`, and has `2^(k − j)` registers. -/
theorem subStart_eq_mul (hp : PlaceOK p) (hk : 10 ≤ k) :
    ∀ j (b : Bag k), b.l = j → j ≤ k - 3 →
      subStartB p k (numStages p k) b = b.x * bagN p k (numStages p k) j ∧
        bagN p k (numStages p k) j * 2 ^ j = 2 ^ k
  | 0, b, hb, _ => by
    have hx : b.x = 0 := by have := b.hx; rw [hb] at this; omega
    have hr : b = Bag.root k := Bag.ext hb hx
    subst hr
    exact ⟨by rw [(inv_stages hp hk _ le_rfl).root, hx, Nat.zero_mul],
      by rw [bagN_root (by omega), pow_zero, Nat.mul_one]⟩
  | j + 1, b, hb, hj => by
    set T := numStages p k
    have hI := inv_stages hp hk T le_rfl
    have hc : bagCard p k T j = 0 := bagCard_final_eq_zero hk (by omega)
    have hPl : b.parent.l = j := by show b.l - 1 = j; omega
    obtain ⟨ihS, ihN⟩ := subStart_eq_mul hp hk j b.parent hPl (by omega)
    have hN := bagN_of_le p k (t := T) (l := j) (by omega)
    rw [hc, Nat.zero_add] at hN
    have hNN : bagN p k T (j + 1) * 2 ^ (j + 1) = 2 ^ k := by rw [← ihN, hN, pow_succ]; ring
    have hN0 : bagN p k T (b.parent.l + 1) ≠ 0 := by
      rw [hPl]; intro h0; rw [h0, Nat.zero_mul] at hNN; exact absurd hNN (by positivity)
    have hPk : b.parent.l < k := by omega
    have ha : aO p k T b.parent.l b.parent.x = 0 := by simp only [aO, hPl, hc, ↓reduceIte]
    have hm : mO p k T b.parent.l = 0 := by simp only [mO, hPl, hc, ↓reduceIte]
    refine ⟨?_, hNN⟩
    have hpx : b.parent.x = b.x / 2 := rfl
    rcases Nat.mod_two_eq_zero_or_one b.x with hx | hx
    · have hS := hI.left b.parent hPk hN0
      rw [Bag.parent_left_eq b (by omega) hx hPk, ha, Nat.add_zero, ihS, hpx, hN] at hS
      rw [hS]
      have := Nat.div_add_mod b.x 2
      rw [hx] at this
      nlinarith
    · have hS := hI.right b.parent hPk hN0
      rw [Bag.parent_right_eq b (by omega) (by omega) hPk, ha, hm, ihS, hpx, hN, hPl] at hS
      rw [hS]
      have := Nat.div_add_mod b.x 2
      rw [hx] at this
      nlinarith

/-- **The final placement tiles the wires**: after `numStages` stages, the subtree of a bag at
    level `k − 3` holds exactly the wires of its block of `8`. (`FinishTiles` of
    `AKS/Uniform/FinishEquiv.lean`, unfolded.) -/
theorem finishTiles (hp : PlaceOK p) (hk : 10 ≤ k) :
    ∀ b : Bag k, b.l = k - 3 → ∀ w : Fin (2 ^ k),
      w ∈ subregs (stages p k (numStages p k)).value b ↔ w.val / 8 = b.x := by
  intro b hb w
  obtain ⟨hS, hN⟩ := subStart_eq_mul hp hk (k - 3) b hb le_rfl
  have h8 : bagN p k (numStages p k) (k - 3) = 8 := by
    have e : 2 ^ k = 8 * 2 ^ (k - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
    rw [e] at hN
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hN
  have h := (inv_stages hp hk _ le_rfl).sub b w
  rw [hS, hb, h8, inN_iff] at h
  rw [h]
  constructor
  · rintro ⟨h1, h2⟩; exact Nat.div_eq_of_lt_le (by linarith) (by linarith)
  · rintro h1; rw [← h1]; constructor <;> omega

theorem finishTiles_seiferas (hk : 10 ≤ k) :
    ∀ b : Bag k, b.l = k - 3 → ∀ w : Fin (2 ^ k),
      w ∈ subregs (stages seiferasParams k (numStages seiferasParams k)).value b ↔
        w.val / 8 = b.x :=
  finishTiles seiferasParams_placeOK hk

end BagPlace

end Uniform

end
