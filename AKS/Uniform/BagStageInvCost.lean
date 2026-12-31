module
/-
  # The Inverse of the Bag Placement Oracle: Cost

  `invProg_cost`: for stages `t ≤ 3k + 3`, levels `l ≤ k`, `x < 2^k` and `r < 2^k`, `invProg` costs
  at most `2048 (k + 1)^2` units of `placeU CP FP k`, so at most
  `2048 (CP.c + FP.c + 10^8) (k + 1)^(CP.d + FP.d + 4)` (as the oracle's outputs,
  `BagPlaceCost6.lean`). Every register stays below `2^(placeS k)`: the subtree start is at most
  `l (k + 3) placeW k` (`subStart_le`), and every value at most `(k + 3)^2 placeW k` (`lt_V`).
-/

public import AKS.Uniform.BagStageInvProg
public import AKS.Uniform.BagPlaceCost6

@[expose] public section

namespace Uniform

namespace BagPlace

variable {p : Params} (hA : p.A ≤ 16) (CP : CardProg p) (FP : FringeProg p)

/-! **Value bounds** -/

theorem lt_V {k x : ℕ} (h : x ≤ (k + 3) ^ 2 * placeW k) : x < 2 ^ placeS k := by
  have h1 : k + 3 ≤ 2 ^ (k + 2) := Nat.lt_two_pow_self
  have h2 : (k + 3) ^ 2 ≤ 2 ^ (2 * k + 4) := by
    rw [show 2 * k + 4 = (k + 2) * 2 by ring, pow_mul]; exact Nat.pow_le_pow_left h1 2
  have h3 : 2 ^ k ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : placeW k ≤ 3 * 2 ^ (5 * k) := by unfold placeW; omega
  have h5 : (k + 3) ^ 2 * placeW k ≤ 2 ^ (2 * k + 4) * (3 * 2 ^ (5 * k)) := Nat.mul_le_mul h2 h4
  have h6 : 2 ^ (2 * k + 4) * 2 ^ (5 * k) * 4 ≤ 2 ^ placeS k := by
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by unfold placeS; omega)
  have h7 : 0 < 2 ^ (2 * k + 4) * 2 ^ (5 * k) := by positivity
  nlinarith

include hA in
theorem ownA_le {k t l x : ℕ} (hl : l ≤ k) : ownA p k t l x ≤ (k + 1) * placeW k := by
  unfold ownA; split
  · exact Nat.zero_le _
  · exact (bagA_le hA t l x).trans (Nat.mul_le_mul_right _ (by omega))

include hA in
theorem ownM_le {k t l : ℕ} : ownM p k t l ≤ placeW k := by
  unfold ownM; split
  · exact Nat.zero_le _
  · exact (bagM_le hA t l).trans (sum_le_placeW k)

include hA in
theorem subStart_le {k t : ℕ} : ∀ j y, j ≤ k → subStart p k t j y ≤ j * ((k + 3) * placeW k)
  | 0, _, _ => by simp [subStart]
  | j + 1, y, hj => by
    rw [subStart_succ]
    have h1 := subStart_le (k := k) (t := t) j (y / 2) (by omega)
    have h2 := ownA_le hA (k := k) (t := t) (l := j) (x := y / 2) (by omega)
    have h3 := ownM_le hA (k := k) (t := t) (l := j)
    have h4 := bagN_le_placeW (p := p) k t (j + 1)
    have e : (j + 1) * ((k + 3) * placeW k) = j * ((k + 3) * placeW k) + (k + 1) * placeW k +
        placeW k + placeW k := by ring
    split <;> omega

/-! **One pass** -/

theorem invTail_cost {k : ℕ} {σ : Store} (hσ : Bnd (placeS k) σ)
    (h5 : σ 5 + σ 9 + σ 14 * (σ 7 + σ 10) < 2 ^ placeS k) (h3 : σ 3 + 1 < 2 ^ placeS k)
    (h4 : 2 * σ 4 + σ 14 < 2 ^ placeS k) :
    (invTail.run σ).2 ≤ 3 * (smallCost (placeS k) + 1) ∧ Bnd (placeS k) (invTail.run σ).1 := by
  have hS := two_le_placeS k
  have a1 := set_step (i := 5) (by omega) hσ
    (bp_tiny hS (e := .add (.add (.reg 5) (.reg 9)) (.mul (.reg 14) (.add (.reg 7) (.reg 10))))
      (by decide)) (by simpa [Expr.val] using h5)
  have a2 := set_step (i := 3) (by omega) a1.2 (bp_tiny hS (e := .add (.reg 3) (.lit 1)) (by decide))
    (by simpa [Expr.val, Prog.run_set] using h3)
  have a3 := set_step (i := 4) (by omega) a2.2
    (bp_tiny hS (e := .add (.mul (.lit 2) (.reg 4)) (.reg 14)) (by decide))
    (by simpa [Expr.val, Prog.run_set] using h4)
  rw [invTail, Prog.run_seq, Prog.run_seq]
  exact ⟨by have := a1.1; have := a2.1; have := a3.1; dsimp only; omega, a3.2⟩

theorem ar_body2 {U s k : ℕ} (hs : s ≤ U) (h1 : 1 ≤ U) :
    s + 1 + (s + 1) + (16 * (k + 1) * U + 3 * s + 1 + (640 * (k + 1) * U + 3 * (s + 1))) ≤
      700 * (k + 1) * U := by
  have : U ≤ (k + 1) * U := Nat.le_mul_of_pos_left _ (by omega)
  have e1 : 700 * (k + 1) * U = 656 * ((k + 1) * U) + 44 * ((k + 1) * U) := by ring
  have e2 : 16 * (k + 1) * U = 16 * ((k + 1) * U) := by ring
  have e3 : 640 * (k + 1) * U = 640 * ((k + 1) * U) := by ring
  omega

include hA in
theorem invBody_step {k t l x r j : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) (hj : j < l)
    (hx : x < 2 ^ k) {s : Store} (h : IInv p k t l x r j s) (hb : Bnd (placeS k) s) :
    ((invBody CP.prog FP.prog).run s).2 ≤ 700 * (k + 1) * placeU CP FP k ∧
      Bnd (placeS k) ((invBody CP.prog FP.prog).run s).1 := by
  have hS := two_le_placeS k
  have hS1 : 1 ≤ placeS k := by omega
  have hsc := sc_le_placeU CP FP k
  have hU1 := one_le_placeU CP FP k
  obtain ⟨h0, h1, h2, h11, h12, h3, h4, h13, h5⟩ := h
  have hcx : x / 2 ^ (l - j) < 2 ^ k := lt_of_le_of_lt (Nat.div_le_self _ _) hx
  have d1 := set_step (i := 13) hS1 hb (bp_tiny hS (e := .div (.reg 13) (.lit 2)) (by decide))
    (lt_of_le_of_lt (Nat.div_le_self _ _) (hb 13))
  set s₁ := ((Prog.set 13 (.div (.reg 13) (.lit 2))).run s).1 with hs₁
  have d2 := set_step (i := 14) hS1 d1.2
    (bp_tiny hS (e := .mod (.div (.reg 11) (.reg 13)) (.lit 2)) (by decide))
    (by
      simp only [Expr.val]
      have h4 : 2 ^ 2 ≤ 2 ^ placeS k := Nat.pow_le_pow_right (by norm_num) hS
      have := Nat.mod_lt (s₁ 11 / s₁ 13) (show 0 < 2 by norm_num)
      omega)
  set s₂ := ((Prog.set 14 (.mod (.div (.reg 11) (.reg 13)) (.lit 2))).run s₁).1 with hs₂
  have hbit : s₂ 14 ≤ 1 := by
    have : s₂ 14 = Expr.val s₁ (.mod (.div (.reg 11) (.reg 13)) (.lit 2)) := by simp [hs₂]
    rw [this]; simp only [Expr.val]; omega
  have e1 : ([.reg 0, .reg 1, .add (.reg 3) (.lit 1)] : List Expr).map (·.val s₂) =
      [k, t, j + 1] := by simp [hs₂, hs₁, Expr.val, h0, h1, h3]
  have d3 := call_step hS1 d2.2 (P := nProg CP.prog) (args := [.reg 0, .reg 1, .add (.reg 3) (.lit 1)])
    (dst := 7) (C := 16 * (k + 1) * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e1]; exact nProg_cost CP FP ht (by omega))
    (by rw [e1, nProg_eval]; exact lt_placeS (le_placeW (bagN_le_placeW k t _)))
  set s₃ := ((Prog.call (nProg CP.prog) [.reg 0, .reg 1, .add (.reg 3) (.lit 1)] 7).run s₂).1
    with hs₃
  have g : ∀ i, i ≠ 7 → i ≠ 13 → i ≠ 14 → s₃ i = s i := fun i a b c ↦ by
    rw [hs₃, call_fst_ne a]; simp [hs₂, hs₁, Function.update_of_ne b, Function.update_of_ne c]
  have g7 : s₃ 7 = bagN p k t (j + 1) := by rw [hs₃, call_fst_self, e1, nProg_eval]
  have g14 : s₃ 14 ≤ 1 := by rw [hs₃, call_fst_ne (by omega)]; exact hbit
  have o := ownProg_cost hA CP FP ht (show j ≤ k by omega) hcx d3.2
    (by rw [g 0 (by omega) (by omega) (by omega), h0]) (by rw [g 1 (by omega) (by omega) (by omega), h1])
    (by rw [g 3 (by omega) (by omega) (by omega), h3]) (by rw [g 4 (by omega) (by omega) (by omega), h4])
  obtain ⟨ou, o9, o10⟩ := ownProg_run CP FP (s := s₃) (k := k) (t := t) (cl := j)
    (cx := x / 2 ^ (l - j)) (by rw [g 0 (by omega) (by omega) (by omega), h0])
    (by rw [g 1 (by omega) (by omega) (by omega), h1]) (by rw [g 3 (by omega) (by omega) (by omega), h3])
    (by rw [g 4 (by omega) (by omega) (by omega), h4])
  set s₄ := ((ownProg CP.prog FP.prog).run s₃).1 with hs₄
  have f5 : s₄ 5 ≤ j * ((k + 3) * placeW k) := by
    rw [ou 5 (by omega) (by omega) (by omega), g 5 (by omega) (by omega) (by omega), h5]
    exact subStart_le hA j _ (by omega)
  have f9 : s₄ 9 ≤ (k + 1) * placeW k := by rw [o9]; exact ownA_le hA (show j ≤ k by omega)
  have f10 : s₄ 10 ≤ placeW k := by rw [o10]; exact ownM_le hA
  have f7 : s₄ 7 ≤ placeW k := by
    rw [ou 7 (by omega) (by omega) (by omega), g7]; exact bagN_le_placeW k t _
  have f14 : s₄ 14 ≤ 1 := by rw [ou 14 (by omega) (by omega) (by omega)]; exact g14
  have f3 : s₄ 3 = j := by rw [ou 3 (by omega) (by omega) (by omega), g 3 (by omega) (by omega) (by omega), h3]
  have f4 : s₄ 4 < 2 ^ k := by
    rw [ou 4 (by omega) (by omega) (by omega), g 4 (by omega) (by omega) (by omega), h4]; exact hcx
  have hW := W_facts k
  have tl := invTail_cost (k := k) o.2
    (by
      apply lt_V
      have hm : s₄ 14 * (s₄ 7 + s₄ 10) ≤ s₄ 7 + s₄ 10 :=
        (Nat.mul_le_mul_right _ f14).trans (by omega)
      have e : (k + 3) ^ 2 * placeW k = (k + 3) * ((k + 3) * placeW k) := by ring
      have hj' : j * ((k + 3) * placeW k) + (k + 3) * placeW k ≤ (k + 3) * ((k + 3) * placeW k) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have e2 : (k + 3) * placeW k = (k + 1) * placeW k + placeW k + placeW k := by ring
      omega)
    (by rw [f3]; exact small_lt (by omega))
    (lt_V (by
      have : 2 ^ k ≤ placeW k := hW.1
      have h9 : 3 * 3 ≤ (k + 3) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have := Nat.mul_le_mul_right (placeW k) h9
      omega))
  have hrun : ((invBody CP.prog FP.prog).run s).2 =
      ((Prog.set 13 (.div (.reg 13) (.lit 2))).run s).2 +
      (((Prog.set 14 (.mod (.div (.reg 11) (.reg 13)) (.lit 2))).run s₁).2 +
      (((Prog.call (nProg CP.prog) [.reg 0, .reg 1, .add (.reg 3) (.lit 1)] 7).run s₂).2 +
      (((ownProg CP.prog FP.prog).run s₃).2 + (invTail.run s₄).2))) := rfl
  have hfin : ((invBody CP.prog FP.prog).run s).1 = (invTail.run s₄).1 := rfl
  rw [hrun, hfin]
  refine ⟨?_, tl.2⟩
  have c1 := d1.1; have c2 := d2.1; have c3 := d3.1; have c4 := o.1; have c5 := tl.1
  simp only [List.length_cons, List.length_nil] at c3
  exact le_trans (by omega) (ar_body2 (k := k) hsc hU1)

end BagPlace

end Uniform

end
