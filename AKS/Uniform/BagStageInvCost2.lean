module
/-
  # The Inverse of the Bag Placement Oracle: Cost of the Whole Program

  `invProg_cost`: for stages `t ≤ 3k + 3`, levels `l ≤ k`, `x < 2^k` and `r < 2^k`, `invProg`
  costs at most `2048 (CP.c + FP.c + 10^8) (k + 1)^(CP.d + FP.d + 4)`, from the passes of
  `BagStageInvCost.lean`, the doubling loop, and the last bag (`invLast_cost`).
-/

public import AKS.Uniform.BagStageInvCost

@[expose] public section

namespace Uniform

namespace BagPlace

variable {p : Params} (hA : p.A ≤ 16) (CP : CardProg p) (FP : FringeProg p)

theorem set_reg {k : ℕ} {σ : Store} (hσ : Bnd (placeS k) σ) (i j : ℕ) :
    ((Prog.set i (.reg j)).run σ).2 ≤ smallCost (placeS k) + 1 ∧
      Bnd (placeS k) ((Prog.set i (.reg j)).run σ).1 :=
  set_step (by have := two_le_placeS k; omega) hσ
    (bp_tiny (two_le_placeS k) ⟨by simp [Expr.nodes], by simp [Expr.maxLit]⟩) (hσ j)

theorem set_lit {k : ℕ} {σ : Store} (hσ : Bnd (placeS k) σ) (i c : ℕ) (hc : c ≤ 1) :
    ((Prog.set i (.lit c)).run σ).2 ≤ smallCost (placeS k) + 1 ∧
      Bnd (placeS k) ((Prog.set i (.lit c)).run σ).1 :=
  set_step (by have := two_le_placeS k; omega) hσ (bp_tiny (two_le_placeS k) (by
    simp only [Expr.nodes, Expr.maxLit]; omega)) (by
      simp only [Expr.val]; have := Nat.one_lt_two_pow (n := placeS k) (by have := two_le_placeS k; omega)
      omega)

theorem invInit_cost {k : ℕ} {σ : Store} (hσ : Bnd (placeS k) σ) :
    (invInit.run σ).2 ≤ 5 * (smallCost (placeS k) + 1) ∧ Bnd (placeS k) (invInit.run σ).1 := by
  have a1 := set_reg hσ 11 3
  have a2 := set_reg a1.2 12 4
  have a3 := set_lit a2.2 3 0 (by omega)
  have a4 := set_lit a3.2 5 0 (by omega)
  have a5 := set_lit a4.2 13 1 (by omega)
  simp only [invInit, Prog.run_seq]
  exact ⟨by have := a1.1; have := a2.1; have := a3.1; have := a4.1; have := a5.1; omega, a5.2⟩

theorem dbl13_cost {k l : ℕ} (hl : l ≤ k) {σ : Store} (hσ : Bnd (placeS k) σ) (h2 : σ 2 = l)
    (h13 : σ 13 = 1) :
    ((Prog.loop (.reg 2) dbl13).run σ).2 ≤ k * (smallCost (placeS k) + 2) +
      smallCost (placeS k) + 1 ∧ Bnd (placeS k) ((Prog.loop (.reg 2) dbl13).run σ).1 := by
  have hS := two_le_placeS k
  exact bp_loop (by omega) hσ (bp_tiny hS (by decide)) (fun j s ↦ s 13 = 2 ^ j)
    (by simp [h13]) (by simp only [Expr.val, h2]; exact hl) fun j hj s hs hb ↦ by
      simp only [Expr.val, h2] at hj
      have v : Expr.val s (.add (.reg 13) (.reg 13)) = 2 ^ (j + 1) := by
        simp only [Expr.val, hs, pow_succ]; ring
      have c := set_step (i := 13) (by omega) hb (bp_tiny hS (e := .add (.reg 13) (.reg 13)) (by decide))
        (by rw [v]; exact tab_lt ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans
          (pow_le_placeW k)))
      refine ⟨c.1, c.2, ?_⟩
      simp [dbl13, Prog.run_set, v]

theorem ar_last {U s k : ℕ} (hs : s ≤ U) (h1 : 1 ≤ U) :
    16 * (k + 1) * U + 3 * s + 1 + (640 * (k + 1) * U + (s + 1 + s + 1 + s + 1)) ≤
      700 * (k + 1) * U := by
  have : U ≤ (k + 1) * U := Nat.le_mul_of_pos_left _ (by omega)
  have e1 : 700 * (k + 1) * U = 656 * ((k + 1) * U) + 44 * ((k + 1) * U) := by ring
  have e2 : 16 * (k + 1) * U = 16 * ((k + 1) * U) := by ring
  have e3 : 640 * (k + 1) * U = 640 * ((k + 1) * U) := by ring
  omega

include hA in
theorem invLast_cost {k t l x r : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) (hx : x < 2 ^ k)
    (hr : r < 2 ^ k) {s : Store} (h : IInv p k t l x r l s) (hb : Bnd (placeS k) s) :
    ((invLast CP.prog FP.prog).run s).2 ≤ 700 * (k + 1) * placeU CP FP k := by
  have hS := two_le_placeS k
  have hS1 : 1 ≤ placeS k := by omega
  have hsc := sc_le_placeU CP FP k
  have hU1 := one_le_placeU CP FP k
  obtain ⟨h0, h1, h2, h11, h12, h3, h4, h13, h5⟩ := h
  rw [Nat.sub_self, pow_zero, Nat.div_one] at h4 h5
  have e1 : ([.reg 0, .reg 1, .add (.reg 3) (.lit 1)] : List Expr).map (·.val s) =
      [k, t, l + 1] := by simp [Expr.val, h0, h1, h3]
  have d3 := call_step hS1 hb (P := nProg CP.prog) (args := [.reg 0, .reg 1, .add (.reg 3) (.lit 1)])
    (dst := 7) (C := 16 * (k + 1) * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e1]; exact nProg_cost CP FP ht (by omega))
    (by rw [e1, nProg_eval]; exact lt_placeS (le_placeW (bagN_le_placeW k t _)))
  set s₃ := ((Prog.call (nProg CP.prog) [.reg 0, .reg 1, .add (.reg 3) (.lit 1)] 7).run s).1
    with hs₃
  have g : ∀ i, i ≠ 7 → s₃ i = s i := fun i a ↦ call_fst_ne a
  have g7 : s₃ 7 = bagN p k t (l + 1) := by rw [hs₃, call_fst_self, e1, nProg_eval]
  have o := ownProg_cost hA CP FP ht hl hx d3.2 (by rw [g 0 (by omega), h0])
    (by rw [g 1 (by omega), h1]) (by rw [g 3 (by omega), h3]) (by rw [g 4 (by omega), h4])
  obtain ⟨ou, o9, o10⟩ := ownProg_run CP FP (s := s₃) (k := k) (t := t) (cl := l) (cx := x)
    (by rw [g 0 (by omega), h0]) (by rw [g 1 (by omega), h1]) (by rw [g 3 (by omega), h3])
    (by rw [g 4 (by omega), h4])
  set s₄ := ((ownProg CP.prog FP.prog).run s₃).1 with hs₄
  have f5 : s₄ 5 ≤ l * ((k + 3) * placeW k) := by
    rw [ou 5 (by omega) (by omega) (by omega), g 5 (by omega), h5]; exact subStart_le hA l _ hl
  have f7 : s₄ 7 ≤ placeW k := by rw [ou 7 (by omega) (by omega) (by omega), g7]; exact bagN_le_placeW k t _
  have f12 : s₄ 12 = r := by rw [ou 12 (by omega) (by omega) (by omega), g 12 (by omega), h12]
  have hW := W_facts k
  have hV : s₄ 5 + 2 * s₄ 7 + s₄ 12 ≤ (k + 3) ^ 2 * placeW k := by
    have e : (k + 3) ^ 2 * placeW k = (k + 3) * ((k + 3) * placeW k) := by ring
    have hj' : l * ((k + 3) * placeW k) + (k + 3) * placeW k ≤ (k + 3) * ((k + 3) * placeW k) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have e2 : (k + 3) * placeW k = (k + 1) * placeW k + placeW k + placeW k := by ring
    have : placeW k ≤ (k + 1) * placeW k := hW.2.1
    omega
  have st : ∀ e : Expr, e.nodes ≤ 100 ∧ e.maxLit ≤ 2 → e.val s₄ ≤ s₄ 5 + 2 * s₄ 7 + s₄ 12 →
      ((Prog.set 0 e).run s₄).2 ≤ smallCost (placeS k) + 1 ∧
        Bnd (placeS k) ((Prog.set 0 e).run s₄).1 := fun e he hv ↦
    set_step hS1 o.2 (bp_tiny hS he) (lt_V (hv.trans hV))
  have i2 := ite_step hS1 o.2 (bp_tiny hS (e := .lt (.reg 12) (.add (.reg 9) (.reg 10))) (by decide))
    (st (.add (.add (.reg 5) (.reg 7)) (.reg 12)) (by decide) (by simp only [Expr.val]; omega))
    (st (.add (.add (.reg 5) (.mul (.lit 2) (.reg 7))) (.reg 12)) (by decide)
      (by simp only [Expr.val]; omega))
  have i1 := ite_step hS1 o.2 (bp_tiny hS (e := .lt (.reg 12) (.reg 9)) (by decide))
    (A := smallCost (placeS k) + 1 + smallCost (placeS k) + 1)
    (by
      have := st (.add (.reg 5) (.reg 12)) (by decide) (by simp only [Expr.val]; omega)
      exact ⟨by omega, this.2⟩) i2
  have hrun : ((invLast CP.prog FP.prog).run s).2 =
      ((Prog.call (nProg CP.prog) [.reg 0, .reg 1, .add (.reg 3) (.lit 1)] 7).run s).2 +
      (((ownProg CP.prog FP.prog).run s₃).2 + (invFin.run s₄).2) := rfl
  rw [hrun]
  have c3 := d3.1; have c4 := o.1; have c5 := i1.1
  simp only [List.length_cons, List.length_nil] at c3
  exact le_trans (by unfold invFin; omega) (ar_last (k := k) hsc hU1)

theorem ar_inv {U s k : ℕ} (hs : s ≤ U) (h1 : 1 ≤ U) :
    5 * (s + 1) + (k * (s + 2) + s + 1 + (s + 1 + (k * (700 * (k + 1) * U + 1) + s + 1 +
      700 * (k + 1) * U))) ≤ 2048 * (k + 1) ^ 2 * U := by
  have h2 : U ≤ (k + 1) * U := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : (k + 1) * U ≤ (k + 1) ^ 2 * U := by
    rw [sq, Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h4 : k * s ≤ (k + 1) * U := Nat.mul_le_mul (by omega) hs
  have h5 : k ≤ (k + 1) * U := (show k ≤ k + 1 by omega).trans (Nat.le_mul_of_pos_right _ h1)
  have e : k * (700 * (k + 1) * U + 1) + 700 * (k + 1) * U = 700 * ((k + 1) ^ 2 * U) + k := by ring
  have e2 : 2048 * (k + 1) ^ 2 * U = 2048 * ((k + 1) ^ 2 * U) := by ring
  have e3 : k * (s + 2) = k * s + 2 * k := by ring
  omega

include hA in
theorem invProg_cost_units {k t l x r : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) (hx : x < 2 ^ l)
    (hr : r < 2 ^ k) :
    (invProg CP.prog FP.prog).cost [k, t, l, x, r] ≤ 2048 * (k + 1) ^ 2 * placeU CP FP k := by
  have hS := two_le_placeS k
  have hS1 : 1 ≤ placeS k := by omega
  have hsc := sc_le_placeU CP FP k
  have hU1 := one_le_placeU CP FP k
  have hxk : x < 2 ^ k := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hl)
  have hb : Bnd (placeS k) (Store.ofList [k, t, l, x, r]) :=
    bnd5 (small_lt (by omega)) (small_lt ht) (small_lt (by omega))
      (tab_lt ((le_of_lt hxk).trans (pow_le_placeW k))) (tab_lt ((le_of_lt hr).trans (pow_le_placeW k)))
  have c1 := invInit_cost hb
  set σ₁ := (invInit.run (Store.ofList [k, t, l, x, r])).1 with hσ₁
  have c2 := dbl13_cost hl c1.2 (by simp [hσ₁, invInit, Prog.run_seq, Prog.run_set, Store.ofList])
    (by simp [hσ₁, invInit, Prog.run_seq, Prog.run_set, Expr.val])
  set σ₂ := ((Prog.loop (.reg 2) dbl13).run σ₁).1 with hσ₂
  have c3 := set_step (i := 4) hS1 c2.2 (bp_tiny hS (e := .div (.reg 11) (.reg 13)) (by decide))
    (lt_of_le_of_lt (Nat.div_le_self _ _) (c2.2 11))
  set σ₃ := ((Prog.set 4 (.div (.reg 11) (.reg 13))).run σ₂).1 with hσ₃
  have h0 := inv_init_inv (p := p) k t l x r
  rw [← hσ₁, ← hσ₂, ← hσ₃] at h0
  have c4 := bp_loop hS1 c3.2 (n := .reg 2) (body := invBody CP.prog FP.prog)
    (bp_tiny hS (by decide)) (IInv p k t l x r) h0 (N := k) (by simp only [Expr.val, h0.2.2.1]; exact hl)
    fun j hj s hs hbs ↦ by
      simp only [Expr.val, h0.2.2.1] at hj
      exact ⟨(invBody_step hA CP FP ht hl hj hxk hs hbs).1, (invBody_step hA CP FP ht hl hj hxk hs hbs).2,
        invBody_inv CP FP hj hs⟩
  set σ₄ := ((Prog.loop (.reg 2) (invBody CP.prog FP.prog)).run σ₃).1 with hσ₄
  have hI : IInv p k t l x r l σ₄ := by
    have hl' := loop_inv (.reg 2) (invBody CP.prog FP.prog) (IInv p k t l x r) σ₃
      (fun j hj _ h ↦ invBody_inv CP FP (by have := h0.2.2.1; simp only [Expr.val] at hj; omega) h) h0
    have hv : Expr.val σ₃ (.reg 2) = l := h0.2.2.1
    rw [hv] at hl'
    exact hl'
  have c5 := invLast_cost hA CP FP ht hl hxk hr hI c4.2
  rw [Prog.cost, invProg, Prog.run_seq, Prog.run_seq, Prog.run_seq, Prog.run_seq, ← hσ₁, ← hσ₂,
    ← hσ₃, ← hσ₄]
  have := c1.1; have := c2.1; have := c3.1; have := c4.1
  exact le_trans (by dsimp only; omega) (ar_inv (k := k) hsc hU1)

include hA in
theorem invProg_cost {k t l x r : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) (hx : x < 2 ^ l)
    (hr : r < 2 ^ k) :
    (invProg CP.prog FP.prog).cost [k, t, l, x, r] ≤
      2048 * (CP.c + FP.c + 10 ^ 8) * (k + 1) ^ (CP.d + FP.d + 4) :=
  cost_poly CP FP (invProg_cost_units hA CP FP ht hl hx hr)

end BagPlace

end Uniform

end
