module
/-
  # The Bag Placement Oracle: Cost of the Descent and the Outputs

  `placeBody_cost`: one step of the descent costs at most `1024 (k + 1)` units, given the range
  facts `CostGood` that every step keeps (`descStep_good`). `placeCore_cost`: `k + 1` steps. The
  outputs `placeLevelProg`, `placeIdxProg`, `placeRankProg` cost at most `2048 (k + 1)^2` units
  (`place*_cost_units`), and with `placeU_le`, at most
  `2048 (CP.c + FP.c + 10^8) (k + 1)^(CP.d + FP.d + 4)` (`place*_cost`), for stages
  `t ≤ 3k + 3` and wires `w < 2^k`.
-/

public import AKS.Uniform.BagPlaceCost5

@[expose] public section

namespace Uniform

namespace BagPlace

variable {p : Params} (hA : p.A ≤ 16) (CP : CardProg p) (FP : FringeProg p)

theorem ar_inner {U s k : ℕ} : s + 1 ≤ 640 * (k + 1) * U + 16 * (s + 1) := by omega

theorem ar_outer {U s k : ℕ} : 1 ≤ 16 * (k + 1) * U + 3 * s + 1 + (640 * (k + 1) * U + 16 * (s + 1) + s + 1) := by
  omega

theorem ar_body {U s k : ℕ} (hs : s ≤ U) (h1 : 1 ≤ U) :
    16 * (k + 1) * U + 3 * s + 1 + (640 * (k + 1) * U + 16 * (s + 1) + s + 1) + s + 1 ≤
      1024 * (k + 1) * U := by
  have : U ≤ (k + 1) * U := Nat.le_mul_of_pos_left _ (by omega)
  have e1 : 1024 * (k + 1) * U = 656 * ((k + 1) * U) + 368 * ((k + 1) * U) := by ring
  have e2 : 16 * (k + 1) * U = 16 * ((k + 1) * U) := by ring
  have e3 : 640 * (k + 1) * U = 640 * ((k + 1) * U) := by ring
  omega

include hA in
theorem placeBody_cost {k t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) {s : Store} {d : DState}
    (hr : DRel k t w s d) (hg : CostGood k w d) (hb : Bnd (placeS k) s) :
    ((placeBody CP.prog FP.prog).run s).2 ≤ 1024 * (k + 1) * placeU CP FP k ∧
      Bnd (placeS k) ((placeBody CP.prog FP.prog).run s).1 := by
  have hS := two_le_placeS k
  have hS1 : 1 ≤ placeS k := by omega
  have hsc := sc_le_placeU CP FP k
  have hU1 := one_le_placeU CP FP k
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hr
  obtain ⟨g1, g2, g3⟩ := hg
  have hcx : d.cx < 2 ^ k := lt_of_lt_of_le g2 (Nat.pow_le_pow_right (by norm_num) g1)
  have e1 : ([.reg 0, .reg 1, .add (.reg 3) (.lit 1)] : List Expr).map (·.val s) =
      [k, t, d.cl + 1] := by simp [Expr.val, h0, h1, h3]
  have c1 := call_step hS1 hb (P := nProg CP.prog) (args := [.reg 0, .reg 1, .add (.reg 3) (.lit 1)])
    (dst := 7) (C := 16 * (k + 1) * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e1]; exact nProg_cost CP FP ht (by omega))
    (by rw [e1, nProg_eval]; exact lt_placeS (le_placeW (bagN_le_placeW k t _)))
  set τ := ((Prog.call (nProg CP.prog) [.reg 0, .reg 1, .add (.reg 3) (.lit 1)] 7).run s).1 with hτ
  have g : ∀ i, i ≠ 7 → τ i = s i := fun i hi ↦ call_fst_ne hi
  have g7 : τ 7 = bagN p k t (d.cl + 1) := by
    rw [hτ, call_fst_self]; rw [e1, nProg_eval]
  have o := ownProg_cost hA CP FP ht g1 hcx c1.2 (by rw [g 0 (by omega), h0])
    (by rw [g 1 (by omega), h1]) (by rw [g 3 (by omega), h3]) (by rw [g 4 (by omega), h4])
  obtain ⟨ou, o9, o10⟩ := ownProg_run CP FP (s := τ) (by rw [g 0 (by omega), h0])
    (by rw [g 1 (by omega), h1]) (by rw [g 3 (by omega), h3]) (by rw [g 4 (by omega), h4])
  set τ₂ := ((ownProg CP.prog FP.prog).run τ).1 with hτ₂
  have hm : MoveOk k τ₂ := by
    obtain ⟨w1, w2, w3⟩ := W_facts k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ou 2 (by omega) (by omega) (by omega), g 2 (by omega), h2]; exact hw
    · rw [ou 3 (by omega) (by omega) (by omega), g 3 (by omega), h3]; exact g1
    · rw [ou 4 (by omega) (by omega) (by omega), g 4 (by omega), h4]; exact hcx
    · rw [ou 5 (by omega) (by omega) (by omega), g 5 (by omega), h5]; omega
    · rw [ou 7 (by omega) (by omega) (by omega), g7]; exact bagN_le_placeW k t _
    · rw [o9]; split
      · exact Nat.zero_le _
      · exact (bagA_le hA t d.cl d.cx).trans (Nat.mul_le_mul_right _ (by omega))
    · rw [o10]; split
      · exact Nat.zero_le _
      · exact (bagM_le hA t d.cl).trans (sum_le_placeW k)
  have mv := moveP_cost o.2 hm
  have hE : ((Prog.seq (ownProg CP.prog FP.prog) moveP).run τ).2 ≤
      640 * (k + 1) * placeU CP FP k + 16 * (smallCost (placeS k) + 1) := by
    rw [Prog.run_seq, ← hτ₂]; exact Nat.add_le_add o.1 mv.1
  have hE2 : Bnd (placeS k) ((Prog.seq (ownProg CP.prog FP.prog) moveP).run τ).1 := by
    rw [Prog.run_seq]; dsimp only; rw [← hτ₂]; exact mv.2
  have st := set_step hS1 c1.2 (i := 6) (bp_tiny hS (e := .lit 1) (by decide))
    (by simp only [Expr.val]; exact Nat.one_lt_two_pow (by omega))
  have i1 := ite_step hS1 c1.2 (bp_tiny hS (e := .eq (.reg 7) (.lit 0)) (by decide))
    (p := .set 6 (.lit 1)) (r := .seq (ownProg CP.prog FP.prog) moveP)
    (A := 640 * (k + 1) * placeU CP FP k + 16 * (smallCost (placeS k) + 1))
    ⟨st.1.trans (ar_inner (U := placeU CP FP k) (k := k)), st.2⟩ ⟨hE, hE2⟩
  have hF := Nat.add_le_add c1.1 i1.1
  have i0 := ite_step hS1 hb (bp_tiny hS (e := .reg 6) (by decide)) (p := .skip)
    (A := 16 * (k + 1) * placeU CP FP k + 3 * smallCost (placeS k) + 1 +
      (640 * (k + 1) * placeU CP FP k + 16 * (smallCost (placeS k) + 1) + smallCost (placeS k) + 1))
    ⟨ar_outer (U := placeU CP FP k) (s := smallCost (placeS k)) (k := k), hb⟩ ⟨by rw [Prog.run_seq, ← hτ]; exact hF, by rw [Prog.run_seq, ← hτ]; exact i1.2⟩
  rw [placeBody]
  exact ⟨i0.1.trans (ar_body hsc hU1), i0.2⟩

include hA in
theorem placeCore_cost {k t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) :
    ((placeCore CP.prog FP.prog).run (Store.ofList [k, t, w])).2 ≤
      (k + 1) * (1024 * (k + 1) * placeU CP FP k + 1) + smallCost (placeS k) + 1 ∧
      Bnd (placeS k) ((placeCore CP.prog FP.prog).run (Store.ofList [k, t, w])).1 := by
  have hS := two_le_placeS k
  have hb : Bnd (placeS k) (Store.ofList [k, t, w]) :=
    bnd3 (small_lt (by omega)) (small_lt ht) (tab_lt ((le_of_lt hw).trans (pow_le_placeW k)))
  exact bp_loop (by omega) hb (n := .add (.reg 0) (.lit 1)) (body := placeBody CP.prog FP.prog)
    (bp_tiny hS (by decide)) (fun _ s ↦ ∃ d, DRel k t w s d ∧ CostGood k w d)
    ⟨DState.init, by simp [DRel, Store.ofList, DState.init], by simp [CostGood, DState.init]⟩
    (by simp [Expr.val, Store.ofList]) fun _ _ s ⟨d, hr, hg⟩ hbs ↦
      ⟨(placeBody_cost hA CP FP ht hw hr hg hbs).1, (placeBody_cost hA CP FP ht hw hr hg hbs).2,
        descStep p k t w d, placeBody_rel CP FP hr, descStep_good hg⟩

theorem ar_core {U s k : ℕ} (hs : s ≤ U) (h1 : 1 ≤ U) :
    (k + 1) * (1024 * (k + 1) * U + 1) + s + 1 + (s + 1) ≤ 2048 * (k + 1) ^ 2 * U := by
  have : U ≤ (k + 1) * U := Nat.le_mul_of_pos_left _ (by omega)
  have : (k + 1) * U ≤ (k + 1) ^ 2 * U := by
    rw [sq, Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have : k + 1 ≤ (k + 1) * U := Nat.le_mul_of_pos_right _ (by omega)
  have e : (k + 1) * (1024 * (k + 1) * U + 1) = 1024 * ((k + 1) ^ 2 * U) + (k + 1) := by ring
  have e2 : 2048 * (k + 1) ^ 2 * U = 2048 * ((k + 1) ^ 2 * U) := by ring
  omega

include hA in
/-- An output of the descent: `placeCore` and one assignment from `out`. -/
theorem placeOut_cost {k t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) {e : Expr}
    (he : e.nodes ≤ 100 ∧ e.maxLit ≤ 2)
    (hv : ∀ s : Store, Bnd (placeS k) s → e.val s < 2 ^ placeS k) :
    ((Prog.seq (placeCore CP.prog FP.prog) (.set 0 e)).run (Store.ofList [k, t, w])).2 ≤
      2048 * (k + 1) ^ 2 * placeU CP FP k := by
  have c := placeCore_cost hA CP FP ht hw
  have c2 := set_step (i := 0) (by have := two_le_placeS k; omega) c.2
    (bp_tiny (two_le_placeS k) he) (hv _ c.2)
  rw [Prog.run_seq]
  exact (Nat.add_le_add c.1 c2.1).trans (ar_core (sc_le_placeU CP FP k) (one_le_placeU CP FP k))

/-- The unit cost is polynomial in `k + 1`. -/
theorem placeU_le (k : ℕ) :
    placeU CP FP k ≤ (CP.c + FP.c + 10 ^ 8) * (k + 1) ^ (CP.d + FP.d + 2) := by
  have h1 : 1 ≤ k + 1 := by omega
  have a : (k + 1) ^ CP.d ≤ (k + 1) ^ (CP.d + FP.d + 2) := Nat.pow_le_pow_right h1 (by omega)
  have b : (k + 1) ^ FP.d ≤ (k + 1) ^ (CP.d + FP.d + 2) := Nat.pow_le_pow_right h1 (by omega)
  have c : (k + 1) ^ 2 ≤ (k + 1) ^ (CP.d + FP.d + 2) := Nat.pow_le_pow_right h1 (by omega)
  have d : smallCost (placeS k) ≤ 10 ^ 8 * (k + 1) ^ 2 := by
    unfold smallCost placeS
    have : (8 * (k + 1) + 1) ^ 2 ≤ 81 * (k + 1) ^ 2 := by nlinarith
    omega
  unfold placeU
  have := Nat.mul_le_mul_left CP.c a
  have := Nat.mul_le_mul_left FP.c b
  have := Nat.mul_le_mul_left (10 ^ 8) c
  have e : (CP.c + FP.c + 10 ^ 8) * (k + 1) ^ (CP.d + FP.d + 2) =
      CP.c * (k + 1) ^ (CP.d + FP.d + 2) + FP.c * (k + 1) ^ (CP.d + FP.d + 2) +
        10 ^ 8 * (k + 1) ^ (CP.d + FP.d + 2) := by ring
  omega

theorem cost_poly {k : ℕ} {x : ℕ} (h : x ≤ 2048 * (k + 1) ^ 2 * placeU CP FP k) :
    x ≤ 2048 * (CP.c + FP.c + 10 ^ 8) * (k + 1) ^ (CP.d + FP.d + 4) := by
  have := Nat.mul_le_mul_left (2048 * (k + 1) ^ 2) (placeU_le CP FP k)
  have e : 2048 * (k + 1) ^ 2 * ((CP.c + FP.c + 10 ^ 8) * (k + 1) ^ (CP.d + FP.d + 2)) =
      2048 * (CP.c + FP.c + 10 ^ 8) * (k + 1) ^ (CP.d + FP.d + 4) := by ring
  omega

include hA in
theorem placeLevelProg_cost {k t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) :
    (placeLevelProg CP.prog FP.prog).cost [k, t, w] ≤
      2048 * (CP.c + FP.c + 10 ^ 8) * (k + 1) ^ (CP.d + FP.d + 4) :=
  cost_poly CP FP (placeOut_cost hA CP FP ht hw (by decide) fun _ h ↦ h 3)

include hA in
theorem placeIdxProg_cost {k t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) :
    (placeIdxProg CP.prog FP.prog).cost [k, t, w] ≤
      2048 * (CP.c + FP.c + 10 ^ 8) * (k + 1) ^ (CP.d + FP.d + 4) :=
  cost_poly CP FP (placeOut_cost hA CP FP ht hw (by decide) fun _ h ↦ h 4)

include hA in
theorem placeRankProg_cost {k t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) :
    (placeRankProg CP.prog FP.prog).cost [k, t, w] ≤
      2048 * (CP.c + FP.c + 10 ^ 8) * (k + 1) ^ (CP.d + FP.d + 4) :=
  cost_poly CP FP (placeOut_cost hA CP FP ht hw (by decide) fun _ h ↦
    lt_of_le_of_lt (Nat.sub_le _ _) (h 2))

end BagPlace

end Uniform

end
