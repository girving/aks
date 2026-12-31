module
/-
  # The Bag Placement Oracle: Costs of `aProg` and `nProg`

  In units of `placeU CP FP k`: `aProg_cost` (`512 (k + 1)`: two loops of at most `k` passes) and
  `nProg_cost` (`16 (k + 1)`: one loop of at most `k + 1` passes).
-/

public import AKS.Uniform.BagPlaceCost2

@[expose] public section

namespace Uniform

namespace BagPlace

variable {p : Params} (hA : p.A ≤ 16) (CP : CardProg p) (FP : FringeProg p)

theorem bnd4 {S a b c d : ℕ} (ha : a < 2 ^ S) (hb : b < 2 ^ S) (hc : c < 2 ^ S) (hd : d < 2 ^ S) :
    Bnd S (Store.ofList [a, b, c, d]) := bnd_ofList (by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl) <;> assumption)

theorem ar_dbl {k U s : ℕ} (h1 : 1 ≤ U) (hs : s ≤ U) : k * (s + 2) ≤ 3 * k * U := by nlinarith

theorem ar_loop {k U c : ℕ} (h1 : 1 ≤ U) : k * (c * U + 1) ≤ (c + 1) * k * U := by nlinarith

theorem ar_le {k U : ℕ} (c : ℕ) : c * U ≤ c * (k + 1) * U := by
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))

/-- The doubling loop. -/
theorem dbl_cost {k l : ℕ} (hl : l ≤ k) {σ : Store} (hσ : Bnd (placeS k) σ) (h2 : σ 2 = l)
    (h5 : σ 5 = 1) :
    ((Prog.loop (.reg 2) dblBody).run σ).2 ≤ k * (smallCost (placeS k) + 2) +
      smallCost (placeS k) + 1 ∧ Bnd (placeS k) ((Prog.loop (.reg 2) dblBody).run σ).1 := by
  have hS := two_le_placeS k
  exact bp_loop (by omega) hσ (bp_tiny hS (by decide)) (fun j s ↦ s 5 = 2 ^ j)
    (by simp [h5]) (by simp only [Expr.val, h2]; exact hl) fun j hj s hs hb ↦ by
      simp only [Expr.val, h2] at hj
      have v : Expr.val s (.add (.reg 5) (.reg 5)) = 2 ^ (j + 1) := by
        simp only [Expr.val, hs, pow_succ]; ring
      have c := set_step (i := 5) (by omega) hb (bp_tiny hS (e := .add (.reg 5) (.reg 5)) (by decide))
        (by rw [v]; exact tab_lt ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans
          (pow_le_placeW k)))
      refine ⟨c.1, c.2, ?_⟩
      simp [dblBody, Prog.run_set, v]

include hA in
theorem aProg_cost {k t l x : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) (hx : x < 2 ^ k) :
    (aProg CP.prog FP.prog).cost [k, t, l, x] ≤ 512 * (k + 1) * placeU CP FP k := by
  have hS := two_le_placeS k
  have hsc := sc_le_placeU CP FP k
  have h1 := one_le_placeU CP FP k
  have hb : Bnd (placeS k) (Store.ofList [k, t, l, x]) :=
    bnd4 (small_lt (by omega)) (small_lt ht) (small_lt (by omega))
      (tab_lt ((le_of_lt hx).trans (pow_le_placeW k)))
  have c1 := set_step (i := 5) (by omega) hb (bp_tiny hS (e := .lit 1) (by decide))
    (by simp only [Expr.val]; exact Nat.one_lt_two_pow (by omega))
  set σ₁ := ((Prog.set 5 (.lit 1)).run (Store.ofList [k, t, l, x])).1 with hσ₁
  have c2 := dbl_cost hl c1.2 (by simp [hσ₁, Store.ofList]) (by simp [hσ₁, Expr.val])
  set σ₂ := ((Prog.loop (.reg 2) dblBody).run σ₁).1 with hσ₂
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := dbl_loop k t l x
  rw [← hσ₁, ← hσ₂] at g0 g1 g2 g3 g4 g5
  have e : ([.reg 0, .sub (.sub (.reg 1) (.reg 2)) (.lit 1), .lit 1] : List Expr).map (·.val σ₂) =
      [k, t - l - 1, 1] := by simp [Expr.val, g0, g1, g2]
  have c3 := call_step (by omega) c2.2 (P := fProg CP.prog FP.prog)
    (args := [.reg 0, .sub (.sub (.reg 1) (.reg 2)) (.lit 1), .lit 1]) (dst := 6)
    (C := 18 * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e]; exact fProg_cost hA CP FP (by omega) (by omega))
    (by rw [e, fProg_eval]; exact bagF_lt hA k _ _)
  set σ₃ := ((Prog.call (fProg CP.prog FP.prog) [.reg 0, .sub (.sub (.reg 1) (.reg 2)) (.lit 1),
    .lit 1] 6).run σ₂).1 with hσ₃
  have hI := aProg_init CP FP ⟨g0, g1, g2, g3, g4, g5⟩
  rw [← hσ₃] at hI
  have c4 := bp_loop (by omega) c3.2 (n := .reg 2) (body := aBody CP.prog FP.prog)
    (bp_tiny hS (by decide)) (AInv p k t l x) hI (N := k) (by simp only [Expr.val, hI.2.2.1]; exact hl)
    fun j hj s hs hbs ↦ by
      simp only [Expr.val, hI.2.2.1] at hj
      exact ⟨(aBody_step hA CP FP ht hl hj hs hbs).1, (aBody_step hA CP FP ht hl hj hs hbs).2,
        aBody_inv CP FP hj hs⟩
  set σ₄ := ((Prog.loop (.reg 2) (aBody CP.prog FP.prog)).run σ₃).1 with hσ₄
  have c5 := set_step (i := 0) (by omega) c4.2 (bp_tiny hS (e := .reg 6) (by decide)) (c4.2 6)
  rw [Prog.cost, aProg, Prog.run_seq, Prog.run_seq, Prog.run_seq, Prog.run_seq, ← hσ₁, ← hσ₂,
    ← hσ₃, ← hσ₄]
  have := c1.1; have := c2.1; have := c3.1; have := c4.1; have := c5.1
  simp only [List.length_cons, List.length_nil] at *
  have m1 := ar_dbl (k := k) h1 hsc
  have m2 := ar_loop (k := k) (c := 160) h1
  have m3 : 512 * (k + 1) * placeU CP FP k = 512 * k * placeU CP FP k + 512 * placeU CP FP k := by
    ring
  have m4 : 3 * k * placeU CP FP k + (160 + 1) * k * placeU CP FP k ≤ 512 * k * placeU CP FP k := by
    rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  omega

/-! **`nProg`** -/

theorem nBody_step {k t l j : ℕ} (ht : t ≤ 3 * k + 3) (hj : j < k + 1 - l) {s : Store}
    (h : NInv p k t l j s) (hb : Bnd (placeS k) s) :
    ((nBody CP.prog).run s).2 ≤ 8 * placeU CP FP k ∧ Bnd (placeS k) ((nBody CP.prog).run s).1 := by
  have hS := two_le_placeS k
  have hsc := sc_le_placeU CP FP k
  have := one_le_placeU CP FP k
  have hU : placeU CP FP k = CP.c * (k + 1) ^ CP.d + FP.c * (k + 1) ^ FP.d + smallCost (placeS k) :=
    rfl
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have e : ([.reg 0, .reg 1, .reg 3] : List Expr).map (·.val s) = [k, t, k - j] := by
    simp [Expr.val, h0, h1, h3]
  have d1 := call_step (by omega) hb (P := CP.prog) (args := [.reg 0, .reg 1, .reg 3]) (dst := 5)
    (C := CP.c * (k + 1) ^ CP.d) (bp_tinyAll hS (by decide))
    (by rw [e]; exact CP.cost_le ht (by omega)) (by rw [e, CP.eval_eq]; exact card_lt k t _)
  set τ₁ := ((Prog.call CP.prog [.reg 0, .reg 1, .reg 3] 5).run s).1 with hτ₁
  have v : Expr.val τ₁ (.add (.reg 5) (.mul (.lit 2) (.reg 4))) = bagN p k t (k - j) := by
    have := bagN_of_le p k (t := t) (l := k - j) (by omega)
    rw [show k - j + 1 = k + 1 - j by omega] at this
    rw [this]; simp [hτ₁, Expr.val, Prog.run_call', e, CP.eval_eq, h4]
  have d2 := set_step (i := 4) (by omega) d1.2
    (bp_tiny hS (e := .add (.reg 5) (.mul (.lit 2) (.reg 4))) (by decide))
    (by
      rw [v]
      exact lt_of_lt_of_le (bagN_lt t _) (Nat.pow_le_pow_right (by norm_num) (by unfold placeS; omega)))
  set τ₂ := ((Prog.set 4 (.add (.reg 5) (.mul (.lit 2) (.reg 4)))).run τ₁).1 with hτ₂
  have d3 := set_step (i := 3) (by omega) d2.2 (bp_tiny hS (e := .sub (.reg 3) (.lit 1)) (by decide))
    (lt_of_le_of_lt (Nat.sub_le _ _) (d2.2 3))
  rw [nBody, Prog.run_seq, Prog.run_seq, ← hτ₁, ← hτ₂]
  refine ⟨?_, d3.2⟩
  have := d1.1; have := d2.1; have := d3.1
  simp only [List.length_cons, List.length_nil] at *
  omega

theorem nProg_cost {k t l : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k + 1) :
    (nProg CP.prog).cost [k, t, l] ≤ 16 * (k + 1) * placeU CP FP k := by
  have hS := two_le_placeS k
  have hsc := sc_le_placeU CP FP k
  have h1 := one_le_placeU CP FP k
  have hb : Bnd (placeS k) (Store.ofList [k, t, l]) :=
    bnd3 (small_lt (by omega)) (small_lt ht) (small_lt (by omega))
  have c1 := set_step (i := 3) (by omega) hb (bp_tiny hS (e := .reg 0) (by decide)) (hb 0)
  set σ₁ := ((Prog.set 3 (.reg 0)).run (Store.ofList [k, t, l])).1 with hσ₁
  have h0 : NInv p k t l 0 σ₁ := by
    simp [hσ₁, NInv, Prog.run_set, Expr.val, Store.ofList, bagN_of_lt p k (show k < k + 1 by omega)]
  have hv : Expr.val σ₁ (.sub (.add (.reg 0) (.lit 1)) (.reg 2)) = k + 1 - l := by
    simp [Expr.val, h0.1, h0.2.2.1]
  have c2 := bp_loop (by omega) c1.2 (n := .sub (.add (.reg 0) (.lit 1)) (.reg 2))
    (body := nBody CP.prog) (bp_tiny hS (by decide)) (NInv p k t l) h0 (N := k + 1) (by omega)
    fun j hj s hs hbs ↦ by
      rw [hv] at hj
      exact ⟨(nBody_step CP FP ht hj hs hbs).1, (nBody_step CP FP ht hj hs hbs).2,
        nBody_inv CP hj hs⟩
  set σ₂ := ((Prog.loop (.sub (.add (.reg 0) (.lit 1)) (.reg 2)) (nBody CP.prog)).run σ₁).1
    with hσ₂
  have c3 := set_step (i := 0) (by omega) c2.2 (bp_tiny hS (e := .reg 4) (by decide)) (c2.2 4)
  rw [Prog.cost, nProg, Prog.run_seq, Prog.run_seq, ← hσ₁, ← hσ₂]
  have := c1.1; have := c2.1; have := c3.1
  have m := ar_loop (k := k + 1) (c := 8) h1
  have m2 : 16 * (k + 1) * placeU CP FP k = (8 + 1) * (k + 1) * placeU CP FP k +
      7 * (k + 1) * placeU CP FP k := by ring
  have m3 := ar_le (k := k) (U := placeU CP FP k) 7
  omega

end BagPlace

end Uniform

end
