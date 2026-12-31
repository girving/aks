module
/-
  # The Bag Placement Oracle: Cost of the Descent

  `ownProg_cost` (`640 (k + 1)` units), `placeBody_cost` (`1024 (k + 1)`), and for the outputs
  `placeLevelProg_cost`, `placeIdxProg_cost`, `placeRankProg_cost`: for stages `t ≤ 3k + 3` and
  wires `w < 2^k`, at most `2048 (k + 1)^2` units of `placeU CP FP k`, so at most
  `2048 (CP.c + FP.c + 10^8) (k + 1)^(CP.d + FP.d + 4)` (`placeU_le`).
-/

public import AKS.Uniform.BagPlaceCost4

@[expose] public section

namespace Uniform

namespace BagPlace

variable {p : Params} (hA : p.A ≤ 16) (CP : CardProg p) (FP : FringeProg p)

theorem bagN_le_placeW (k t l : ℕ) : bagN p k t l ≤ placeW k := by
  have h := bagN_lt (p := p) (k := k) t l
  have h2 : 2 ^ (2 * k + 1) ≤ 2 * 2 ^ (5 * k) := by
    rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := Nat.zero_le (2 ^ k)
  unfold placeW; omega

theorem ar_own {U s k a b c : ℕ} (ha : a ≤ 6 * U + 3 * s + 1) (hs : s ≤ U) (h1 : 1 ≤ U)
    (hb : b ≤ 512 * (k + 1) * U + 4 * s + 1 + (48 * U + 3 * s + 1) + s + 1) (hc : c = b) :
    a + c ≤ 640 * (k + 1) * U := by
  subst hc
  have : U ≤ (k + 1) * U := Nat.le_mul_of_pos_left _ (by omega)
  have e1 : 640 * (k + 1) * U = 512 * ((k + 1) * U) + 128 * ((k + 1) * U) := by ring
  have e2 : 512 * (k + 1) * U = 512 * ((k + 1) * U) := by ring
  omega

include hA in
theorem ownProg_cost {k t cl cx : ℕ} (ht : t ≤ 3 * k + 3) (hcl : cl ≤ k) (hcx : cx < 2 ^ k)
    {σ : Store} (hσ : Bnd (placeS k) σ) (h0 : σ 0 = k) (h1 : σ 1 = t) (h3 : σ 3 = cl)
    (h4 : σ 4 = cx) :
    ((ownProg CP.prog FP.prog).run σ).2 ≤ 640 * (k + 1) * placeU CP FP k ∧
      Bnd (placeS k) ((ownProg CP.prog FP.prog).run σ).1 := by
  have hS := two_le_placeS k
  have hS1 : 1 ≤ placeS k := by omega
  have hsc := sc_le_placeU CP FP k
  have hU1 := one_le_placeU CP FP k
  have e1 : ([.reg 0, .reg 1, .reg 3] : List Expr).map (·.val σ) = [k, t, cl] := by
    simp [Expr.val, h0, h1, h3]
  have c1 := call_step hS1 hσ (P := cardGProg CP.prog) (args := [.reg 0, .reg 1, .reg 3]) (dst := 8)
    (C := 6 * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e1]; exact cardG_run CP FP ht (by omega))
    (by rw [e1, cardGProg_eval]; exact card_lt k t cl)
  set τ := ((Prog.call (cardGProg CP.prog) [.reg 0, .reg 1, .reg 3] 8).run σ).1 with hτ
  have g : ∀ i, i ≠ 8 → τ i = σ i := fun i hi ↦ call_fst_ne hi
  have e2 : ([.reg 0, .reg 1, .reg 3, .reg 4] : List Expr).map (·.val τ) = [k, t, cl, cx] := by
    simp [Expr.val, g, h0, h1, h3, h4]
  have e3 : ([.reg 0, .reg 1, .reg 3] : List Expr).map (·.val τ) = [k, t, cl] := by
    simp [Expr.val, g, h0, h1, h3]
  have hb := c1.2
  have a1 := call_step hS1 hb (P := aProg CP.prog FP.prog) (args := [.reg 0, .reg 1, .reg 3, .reg 4])
    (dst := 9) (C := 512 * (k + 1) * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e2]; exact aProg_cost hA CP FP ht hcl hcx)
    (by
      rw [e2, aProg_eval]
      exact lt_placeS ((bagA_le hA t cl cx).trans (Nat.mul_le_mul_right _ (by omega))))
  set τ₂ := ((Prog.call (aProg CP.prog FP.prog) [.reg 0, .reg 1, .reg 3, .reg 4] 9).run τ).1 with hτ₂
  have e4 : ([.reg 0, .reg 1, .reg 3] : List Expr).map (·.val τ₂) = [k, t, cl] := by
    rw [← e3]; simp [hτ₂, Expr.val, Prog.run_call']
  have a2 := call_step hS1 a1.2 (P := mProg CP.prog FP.prog) (args := [.reg 0, .reg 1, .reg 3])
    (dst := 10) (C := 48 * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e4]; exact mProg_cost hA CP FP ht hcl) (by rw [e4, mProg_eval]; exact bagM_lt hA k t cl)
  have b1 := set_step hS1 hb (i := 9) (bp_tiny hS (e := .lit 0) (by decide)) (by
    simp only [Expr.val]; positivity)
  have b2 := set_step hS1 b1.2 (i := 10) (bp_tiny hS (e := .lit 0) (by decide)) (by
    simp only [Expr.val]; positivity)
  have hA' : ((Prog.seq (.call (aProg CP.prog FP.prog) [.reg 0, .reg 1, .reg 3, .reg 4] 9)
      (.call (mProg CP.prog FP.prog) [.reg 0, .reg 1, .reg 3] 10)).run τ).2 ≤
      512 * (k + 1) * placeU CP FP k + 4 * smallCost (placeS k) + 1 +
        (48 * placeU CP FP k + 3 * smallCost (placeS k) + 1) := by
    rw [Prog.run_seq, ← hτ₂]; exact Nat.add_le_add a1.1 a2.1
  have hB' : ((Prog.seq (.set 9 (.lit 0)) (.set 10 (.lit 0))).run τ).2 ≤
      512 * (k + 1) * placeU CP FP k + 4 * smallCost (placeS k) + 1 +
        (48 * placeU CP FP k + 3 * smallCost (placeS k) + 1) := by
    rw [Prog.run_seq]
    exact (Nat.add_le_add b1.1 b2.1).trans (by omega)
  have i1 := ite_step hS1 hb (bp_tiny hS (e := .eq (.reg 8) (.lit 0)) (by decide))
    ⟨hB', by rw [Prog.run_seq]; exact b2.2⟩ ⟨hA', by rw [Prog.run_seq, ← hτ₂]; exact a2.2⟩
  rw [ownProg, Prog.run_seq, ← hτ]
  exact ⟨ar_own c1.1 hsc hU1 i1.1 rfl, i1.2⟩

end BagPlace

end Uniform

end
