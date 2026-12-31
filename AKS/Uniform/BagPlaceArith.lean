module
/-
  # The Bag Placement Step: Arithmetic

  The interval arithmetic behind one stage of the placement invariant
  (`AKS/Uniform/BagPlaceStep.lean`), as plain statements about natural numbers. A bag owns
  `Own S A M L N` (an interval minus its children's subtrees), with `s = N − 2L` registers;
  its split sends ranks `[0, F)` and `[F + 2H, s)` up and `[F, F + H)`, `[F + H, F + 2H)` down,
  `H = s/2 − F`. With the no-clamp facts `F ≤ A ≤ s/2`, `A + M ≤ s`, `top ≤ Z ≤ s − s/2`
  (`Z = s − A − M`, `top = s − F − 2H`), the new subtrees are again intervals:
  - an active bag loses its fringes: `[S + F, S + F + N')` (`act_kids`, `act_nokids`);
  - a child of an active bag gains its parent's piece: `[S_P + F, …)` on the left,
    `[S_P + F + H + L, …)` on the right (`left_kids`, `right_kids`, and the `nokids` forms).
-/

public import AKS.Bags.SplitRank

@[expose] public section

namespace Uniform

namespace BagPlace

namespace Arith

open SplitRank

/-- An active bag with nonempty child subtrees loses its two fringes. -/
theorem act_kids {S A M L N F s N' w : ℕ} (hs : N = s + 2 * L) (h1 : F ≤ A) (h2 : A ≤ s / 2)
    (h3 : A + M ≤ s) (h4 : s - F - 2 * (s / 2 - F) ≤ s - A - M)
    (hN' : N' + (s - 2 * (s / 2 - F)) = N) :
    ((S ≤ w ∧ w < S + N) ∧ ¬(Own S A M L N w ∧
      (ownRank S A M L w < F ∨ F + 2 * ((N - 2 * L) / 2 - F) ≤ ownRank S A M L w))) ↔
      (S + F ≤ w ∧ w < S + F + N') := by
  unfold Own ownRank
  constructor
  · rintro ⟨⟨h6, h7⟩, h8⟩
    by_contra h9
    apply h8
    split_ifs <;> omega
  · intro ⟨h6, h7⟩
    refine ⟨⟨by omega, by omega⟩, fun ⟨⟨_, _, h8, h9⟩, h10⟩ ↦ ?_⟩
    split_ifs at h10 <;> omega

/-- An active bag with empty child subtrees loses its two fringes. -/
theorem act_nokids {S N F N' w : ℕ} (hN' : N' + (N - 2 * (N / 2 - F)) = N) :
    ((S ≤ w ∧ w < S + N) ∧ ¬(Own S 0 0 0 N w ∧
      (ownRank S 0 0 0 w < F ∨ F + 2 * ((N - 2 * 0) / 2 - F) ≤ ownRank S 0 0 0 w))) ↔
      (S + F ≤ w ∧ w < S + F + N') := by
  unfold Own ownRank
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero, ite_self]
  omega

/-- The left child of an active bag with nonempty child subtrees gains its parent's piece. -/
theorem left_kids {S A M L N F s N' w : ℕ} (hs : N = s + 2 * L) (h1 : F ≤ A) (h2 : A ≤ s / 2)
    (h3 : A + M ≤ s) (h5 : s - A - M ≤ s - s / 2)
    (hN' : N' = L + (s / 2 - F)) :
    ((S + A ≤ w ∧ w < S + A + L) ∨ (Own S A M L N w ∧
      (F ≤ ownRank S A M L w ∧ ownRank S A M L w < F + ((N - 2 * L) / 2 - F)))) ↔
      (S + F ≤ w ∧ w < S + F + N') := by
  unfold Own ownRank
  constructor
  · rintro (h6 | ⟨⟨h6, h7, h8, h9⟩, h10⟩)
    · omega
    · split_ifs at h10 <;> omega
  · intro ⟨h6, h7⟩
    by_cases h8 : S + A ≤ w ∧ w < S + A + L
    · exact .inl h8
    · refine .inr ⟨⟨by omega, by omega, h8, by omega⟩, ?_⟩
      split_ifs <;> omega

/-- The right child of an active bag with nonempty child subtrees gains its parent's piece. -/
theorem right_kids {S A M L N F s N' w : ℕ} (hs : N = s + 2 * L) (h1 : F ≤ A) (h2 : A ≤ s / 2)
    (h3 : A + M ≤ s) (h4 : s - F - 2 * (s / 2 - F) ≤ s - A - M) (h5 : s - A - M ≤ s - s / 2)
    (hN' : N' = L + (s / 2 - F)) :
    ((S + A + L + M ≤ w ∧ w < S + A + L + M + L) ∨ (Own S A M L N w ∧
      (F + ((N - 2 * L) / 2 - F) ≤ ownRank S A M L w ∧
        ownRank S A M L w < F + 2 * ((N - 2 * L) / 2 - F)))) ↔
      (S + F + (s / 2 - F) + L ≤ w ∧ w < S + F + (s / 2 - F) + L + N') := by
  unfold Own ownRank
  constructor
  · rintro (h6 | ⟨⟨h6, h7, h8, h9⟩, h10⟩)
    · omega
    · split_ifs at h10 <;> omega
  · intro ⟨h6, h7⟩
    by_cases h8 : S + A + L + M ≤ w ∧ w < S + A + L + M + L
    · exact .inl h8
    · refine .inr ⟨⟨by omega, by omega, by omega, fun h ↦ h8 (by omega)⟩, ?_⟩
      split_ifs <;> omega

/-- The left child of an active bag whose child subtrees are empty gains its parent's piece. -/
theorem left_nokids {S S' N F N' w : ℕ} (hN' : N' = N / 2 - F) :
    ((S' ≤ w ∧ w < S' + 0) ∨ (Own S 0 0 0 N w ∧
      (F ≤ ownRank S 0 0 0 w ∧ ownRank S 0 0 0 w < F + ((N - 2 * 0) / 2 - F)))) ↔
      (S + F ≤ w ∧ w < S + F + N') := by
  unfold Own ownRank
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero, ite_self]
  omega

/-- The right child of an active bag whose child subtrees are empty gains its parent's piece. -/
theorem right_nokids {S S' N F N' w : ℕ} (hN' : N' = N / 2 - F) :
    ((S' ≤ w ∧ w < S' + 0) ∨ (Own S 0 0 0 N w ∧
      (F + ((N - 2 * 0) / 2 - F) ≤ ownRank S 0 0 0 w ∧
        ownRank S 0 0 0 w < F + 2 * ((N - 2 * 0) / 2 - F)))) ↔
      (S + F + (N / 2 - F) + 0 ≤ w ∧ w < S + F + (N / 2 - F) + 0 + N') := by
  unfold Own ownRank
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero, ite_self]
  omega

/-! **Children's starts after the stage** (`AKS/Uniform/BagPlaceStep3.lean`)

For a bag inactive at stage `t` (so active at `t + 1`) with parent `P` (size `s`, fringe `F`,
`H = s/2 − F`, own `A`, `M`) and old children of size `sL`, fringe `FL`: the new `A'` and `M'` of
the spec, `0` when the bag is empty after the stage (`c' = 0`). -/

/-- The left child of an active bag at the previous stage: the new child starts line up. -/
theorem child_even {SP A F s sL FL NL NL2 N1 c' : ℕ} (h1 : F ≤ A) (h2 : A ≤ s / 2)
    (hc' : c' = (s / 2 - F) + 2 * (sL - 2 * (sL / 2 - FL))) (hNL : NL = sL + 2 * NL2)
    (hN1 : N1 + (sL - 2 * (sL / 2 - FL)) = NL) (hL : NL2 ≠ 0 → FL ≤ sL / 2) (hne : N1 ≠ 0) :
    SP + A + FL = SP + F + (if c' = 0 then 0 else A - F + FL) ∧
      SP + A + NL + FL = SP + F + (if c' = 0 then 0 else A - F + FL) + N1 +
        (if c' = 0 then 0 else sL - FL - 2 * (sL / 2 - FL) + FL) := by
  by_cases h : NL2 = 0
  · split_ifs <;> constructor <;> omega
  · have := hL h; split_ifs <;> constructor <;> omega

/-- The right child of an active bag at the previous stage. -/
theorem child_odd {SP A M F s N sL FL NL NL2 N1 c' : ℕ} (h1 : F ≤ A) (h2 : A ≤ s / 2)
    (h3 : A + M ≤ s) (h4 : s - F - 2 * (s / 2 - F) ≤ s - A - M) (h5 : s - A - M ≤ s - s / 2)
    (hc' : c' = (s / 2 - F) + 2 * (sL - 2 * (sL / 2 - FL))) (hNL : NL = sL + 2 * NL2)
    (hN1 : N1 + (sL - 2 * (sL / 2 - FL)) = NL) (hL : NL2 ≠ 0 → FL ≤ sL / 2) (hne : N1 ≠ 0) :
    SP + A + N + M + FL =
        SP + F + ((s / 2 - F) + N) + (if c' = 0 then 0 else A + M - (F + (s / 2 - F)) + FL) ∧
      SP + A + N + M + NL + FL =
        SP + F + ((s / 2 - F) + N) + (if c' = 0 then 0 else A + M - (F + (s / 2 - F)) + FL) +
          N1 + (if c' = 0 then 0 else sL - FL - 2 * (sL / 2 - FL) + FL) := by
  by_cases h : NL2 = 0
  · split_ifs <;> constructor <;> omega
  · have := hL h; split_ifs <;> constructor <;> omega

/-- The root, inactive at the previous stage. -/
theorem child_root {S sL FL NL NL2 N1 c' : ℕ} (hc' : c' = 2 * (sL - 2 * (sL / 2 - FL)))
    (hNL : NL = sL + 2 * NL2) (hN1 : N1 + (sL - 2 * (sL / 2 - FL)) = NL)
    (hL : NL2 ≠ 0 → FL ≤ sL / 2) (hne : N1 ≠ 0) :
    S + FL = S + (if c' = 0 then 0 else FL) ∧
      S + NL + FL = S + (if c' = 0 then 0 else FL) + N1 +
        (if c' = 0 then 0 else sL - FL - 2 * (sL / 2 - FL) + FL) := by
  by_cases h : NL2 = 0
  · split_ifs <;> constructor <;> omega
  · have := hL h; split_ifs <;> constructor <;> omega

end Arith

end BagPlace

end Uniform

end
