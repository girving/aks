module
/-
  # One Stage of the Bag Tree: Costs of the Guards, the Locate and Embedding Programs

  `guard_cost`: a guarded program costs its core's cost (only where the guard holds) plus a few
  small expressions. `partCore_cost`, `embCore_cost`: the cores of `partP` and `embP` on valid
  inputs, at most `3 C (k + 1)^15` plus lower terms (`C = seiferasPlaceC`, the oracle's
  constant), with every register below `2^(8 (k + 1))` (`placeS`).
-/

public import AKS.Uniform.BagStageDepth
public import AKS.Uniform.BagStageInvCost2
public import AKS.Uniform.BagPlaceCost4
public import AKS.Uniform.BagCardCost2

@[expose] public section

namespace Uniform

namespace BagStage

open BagPlace

variable {σ : Store}

/-- A guarded program: the guard, then its core where the guard holds. -/
theorem guard_cost {g : Expr} {core : Prog} {n S A : ℕ} {xs : List ℕ} (hS : 2 ≤ S)
    (hσ : Bnd S (Store.ofList xs)) (hg : g.nodes ≤ 100 ∧ g.maxLit ≤ 2)
    (hc : g.val (Store.ofList xs) ≠ 0 → core.cost ((List.range n).map (Store.ofList xs)) ≤ A) :
    (guard g core n).cost xs ≤ A + (n + 2) * smallCost S + 3 := by
  have hgc := Expr.tiny_cost (by omega) hσ (bp_tiny hS hg)
  have e2 : (n + 2) * smallCost S = n * smallCost S + 2 * smallCost S := by ring
  unfold guard Prog.cost
  rw [Prog.run_ite]
  by_cases h : g.val (Store.ofList xs) ≠ 0
  · rw [ite_eq_left h, Prog.call_cost]
    have ha := tiny_args_cost (by omega) hσ ((List.range n).map Expr.reg) (fun e he ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp he; exact tiny_reg i)
    have e : ((List.range n).map Expr.reg).map (·.val (Store.ofList xs)) =
        (List.range n).map (Store.ofList xs) := by
      simp only [List.map_map, Function.comp_def, Expr.val]
    rw [e]
    simp only [List.length_map, List.length_range] at ha
    have := hc h
    omega
  · rw [ite_eq_right h, Prog.set_cost]
    have := Expr.tiny_cost (by omega) hσ (e := .lit 0) (bp_tiny hS (by decide))
    omega

/-- The oracle's level and index are in range. -/
theorem placeSpec_good (k t w : ℕ) :
    (placeSpec seiferasParams k t w).1 ≤ k ∧
      (placeSpec seiferasParams k t w).2.1 < 2 ^ (placeSpec seiferasParams k t w).1 := by
  have h : ∀ n, CostGood k w ((descStep seiferasParams k t w)^[n] DState.init) := by
    intro n
    induction n with
    | zero => exact ⟨Nat.zero_le _, by simp [DState.init], Nat.zero_le _⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact descStep_good ih
  exact ⟨(h (k + 1)).1, (h (k + 1)).2.1⟩

theorem seiferasLevel_eval (k t w : ℕ) :
    seiferasLevelProg.eval [k, t, w] = (placeSpec seiferasParams k t w).1 :=
  placeLevelProg_eval seiferasCard seiferasFringe k t w

theorem seiferasIdx_eval (k t w : ℕ) :
    seiferasIdxProg.eval [k, t, w] = (placeSpec seiferasParams k t w).2.1 :=
  placeIdxProg_eval seiferasCard seiferasFringe k t w

theorem seiferasRank_eval (k t w : ℕ) :
    seiferasRankProg.eval [k, t, w] = (placeSpec seiferasParams k t w).2.2 :=
  placeRankProg_eval seiferasCard seiferasFringe k t w

theorem pow_lt_placeS {k l : ℕ} (hl : l ≤ k + 1) : 2 ^ l < 2 ^ placeS k :=
  Nat.pow_lt_pow_right (by norm_num) (by unfold placeS; omega)

/-- The core of `partP` on a wire `w < 2^k`. -/
theorem partCore_cost {k t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) :
    partCore.cost [k, t, w] ≤ 3 * (seiferasPlaceC * (k + 1) ^ 15) + 10 ^ 16 * (k + 1) ^ 8 +
      8 * (k + 3) ^ 3 + 20 * smallCost (placeS k) + 10 := by
  have hS := two_le_placeS k
  have hS1 : 1 ≤ placeS k := by omega
  obtain ⟨hl, hx⟩ := placeSpec_good k t w
  set l := (placeSpec seiferasParams k t w).1
  set x := (placeSpec seiferasParams k t w).2.1
  have hwS : w < 2 ^ placeS k := hw.trans (pow_lt_placeS (by omega))
  have hσ : Bnd (placeS k) (Store.ofList [k, t, w]) :=
    bnd3 (small_lt (by omega)) (small_lt ht) hwS
  have e0 : ([.reg 0, .reg 1, .reg 2] : List Expr).map (·.val (Store.ofList [k, t, w])) =
      [k, t, w] := rfl
  have c1 := call_step hS1 hσ (P := seiferasLevelProg) (args := [.reg 0, .reg 1, .reg 2])
    (dst := 3) (C := seiferasPlaceC * (k + 1) ^ 15) (bp_tinyAll hS (by decide)) (by rw [e0]; exact seiferasLevelProg_cost ht hw)
    (by rw [e0, seiferasLevel_eval]; exact small_lt (by omega))
  set σ₁ := ((Prog.call seiferasLevelProg [.reg 0, .reg 1, .reg 2] 3).run
    (Store.ofList [k, t, w])).1 with hσ₁
  have e1 : ([.reg 0, .reg 1, .reg 2] : List Expr).map (·.val σ₁) = [k, t, w] := by
    simp [Expr.val, hσ₁, call_fst_ne, Store.ofList]
  have c2 := call_step hS1 c1.2 (P := seiferasIdxProg) (args := [.reg 0, .reg 1, .reg 2])
    (dst := 4) (C := seiferasPlaceC * (k + 1) ^ 15) (bp_tinyAll hS (by decide)) (by rw [e1]; exact seiferasIdxProg_cost ht hw)
    (by rw [e1, seiferasIdx_eval]; exact hx.trans (pow_lt_placeS (by omega)))
  set σ₂ := ((Prog.call seiferasIdxProg [.reg 0, .reg 1, .reg 2] 4).run σ₁).1 with hσ₂
  have e2 : ([.reg 0, .reg 1, .reg 2] : List Expr).map (·.val σ₂) = [k, t, w] := by
    rw [← e1]; simp [Expr.val, hσ₂, call_fst_ne]
  have c3 := call_step hS1 c2.2 (P := seiferasRankProg) (args := [.reg 0, .reg 1, .reg 2])
    (dst := 5) (C := seiferasPlaceC * (k + 1) ^ 15) (bp_tinyAll hS (by decide)) (by rw [e2]; exact seiferasRankProg_cost ht hw)
    (by
      rw [e2, seiferasRank_eval]
      exact lt_of_le_of_lt (Nat.sub_le _ _) hwS)
  set σ₃ := ((Prog.call seiferasRankProg [.reg 0, .reg 1, .reg 2] 5).run σ₂).1 with hσ₃
  have r3 : σ₃ 3 = l := by
    rw [hσ₃, call_fst_ne (by omega), hσ₂, call_fst_ne (by omega), hσ₁, call_fst_self, e0,
      seiferasLevel_eval]
  have r4 : σ₃ 4 = x := by
    rw [hσ₃, call_fst_ne (by omega), hσ₂, call_fst_self, e1, seiferasIdx_eval]
  have e3 : ([.reg 0, .reg 1, .reg 3] : List Expr).map (·.val σ₃) = [k, t, l] := by
    have a : σ₃ 0 = k := by
      have := congrArg (·.head?) e2
      simp only [Expr.val, List.map_cons, List.head?_cons, Option.some.injEq] at this
      rw [hσ₃, call_fst_ne (by omega), this]
    have b : σ₃ 1 = t := by
      have := congrArg (·[1]?) e2
      simp only [Expr.val, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at this
      rw [hσ₃, call_fst_ne (by omega), this]
    simp [Expr.val, a, b, r3]
  have c4 := call_step hS1 c3.2 (P := bagCardProg) (args := [.reg 0, .reg 1, .reg 3])
    (dst := 6) (C := 10 ^ 16 * (k + 1) ^ 8) (bp_tinyAll hS (by decide)) (by rw [e3]; exact bagCardProg_cost_poly ht hl)
    (by rw [e3, bagCardProg_eval]; exact card_lt k t l)
  set σ₄ := ((Prog.call bagCardProg [.reg 0, .reg 1, .reg 3] 6).run σ₃).1 with hσ₄
  have q3 : σ₄ 3 = l := by rw [hσ₄, call_fst_ne (by omega), r3]
  have q4 : σ₄ 4 = x := by rw [hσ₄, call_fst_ne (by omega), r4]
  have ep : ([.reg 3] : List Expr).map (·.val σ₄) = [l] := by simp [Expr.val, q3]
  have p1 := call_step hS1 c4.2 (P := pow2Prog) (args := [.reg 3]) (dst := 7)
    (C := 8 * (k + 3) ^ 3) (bp_tinyAll hS (by decide))
    (by rw [ep]; exact (pow2Prog_cost l).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)))
    (by rw [ep, pow2Prog_eval]; exact pow_lt_placeS (by omega))
  set σ₅ := ((Prog.call pow2Prog [.reg 3] 7).run σ₄).1 with hσ₅
  have p2 := set_step hS1 p1.2 (i := 0) (bp_tiny hS (e := .add (.reg 7) (.reg 4)) (by decide))
    (by
      simp only [Expr.val]
      rw [hσ₅, call_fst_self, ep, pow2Prog_eval, call_fst_ne (by omega), q4]
      have : 2 ^ l + x < 2 ^ (l + 1) := by rw [pow_succ]; omega
      exact this.trans (pow_lt_placeS (by omega)))
  have p3 := set_step hS1 c4.2 (i := 0) (bp_tiny hS (e := .lit 0) (by decide))
    (by simp only [Expr.val]; positivity)
  have i1 := ite_step hS1 c4.2 (A := 8 * (k + 3) ^ 3 + 2 * smallCost (placeS k) + 2)
    (bp_tiny hS (e := .lt (.reg 5) (.mul (.lit 2) (.div (.reg 6) (.lit 2)))) (by decide))
    (p := .seq (.call pow2Prog [.reg 3] 7) (.set 0 (.add (.reg 7) (.reg 4))))
    (r := .set 0 (.lit 0))
    (by
      rw [Prog.run_seq, ← hσ₅]
      simp only [List.length_cons, List.length_nil] at p1
      exact ⟨by omega, p2.2⟩)
    ⟨by omega, p3.2⟩
  simp only [List.length_cons, List.length_nil] at c1 c2 c3 c4
  have h := seq_step ⟨c1.1, c1.2⟩ (seq_step ⟨c2.1, c2.2⟩ (seq_step ⟨c3.1, c3.2⟩
    (seq_step ⟨c4.1, c4.2⟩ i1)))
  unfold Prog.cost
  rw [partCore]
  exact h.1.trans (by omega)

/-- The core of `embP` on a part `j` and a rank `a < 2^k`. -/
theorem embCore_cost {k t j a : ℕ} (ht : t ≤ 3 * k + 3) (hj : j < count k) (ha : a < 2 ^ k) :
    embCore.cost [k, t, j, a] ≤ seiferasPlaceC * (k + 1) ^ 15 + 8 * (k + 3) ^ 3 +
      10 * smallCost (placeS k) + 5 := by
  have hS := two_le_placeS k
  have hS1 : 1 ≤ placeS k := by omega
  have hl := lvlOf_le hj
  have hjS : j < 2 ^ placeS k := by
    have := lt_pow_lvlOf j
    exact lt_of_lt_of_le (by omega) (pow_lt_placeS (k := k) (l := lvlOf j + 1) (by omega)).le
  have hσ : Bnd (placeS k) (Store.ofList [k, t, j, a]) :=
    bnd4 (small_lt (by omega)) (small_lt ht) hjS (ha.trans (pow_lt_placeS (by omega)))
  have b1 := set_step hS1 hσ (i := 4) (bp_tiny hS (e := lvlE 2) (by decide))
    (by
      show (j + 1).size - 1 < _
      exact lt_of_le_of_lt hl (small_lt (by omega)))
  set σ₁ := ((Prog.set 4 (lvlE 2)).run (Store.ofList [k, t, j, a])).1 with hσ₁
  have g : ∀ i, i ≠ 4 → σ₁ i = Store.ofList [k, t, j, a] i := fun i hi ↦ by
    simp [hσ₁, Prog.run_set, Function.update_of_ne hi]
  have v4 : σ₁ 4 = lvlOf j := by simp [hσ₁, Prog.run_set, Expr.val, lvlE, Store.ofList, lvlOf]
  have ep : ([.reg 4] : List Expr).map (·.val σ₁) = [lvlOf j] := by simp [Expr.val, v4]
  have p1 := call_step hS1 b1.2 (P := pow2Prog) (args := [.reg 4]) (dst := 5)
    (C := 8 * (k + 3) ^ 3) (bp_tinyAll hS (by decide))
    (by rw [ep]; exact (pow2Prog_cost _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)))
    (by rw [ep, pow2Prog_eval]; exact pow_lt_placeS (by omega))
  set σ₂ := ((Prog.call pow2Prog [.reg 4] 5).run σ₁).1 with hσ₂
  have args : ([.reg 0, .reg 1, .reg 4, .sub (.add (.reg 2) (.lit 1)) (.reg 5), .reg 3] :
      List Expr).map (·.val σ₂) = [k, t, lvlOf j, idxOf j, a] := by
    have h5 : σ₂ 5 = 2 ^ lvlOf j := by rw [hσ₂, call_fst_self, ep, pow2Prog_eval]
    have f : ∀ i, i ≠ 4 → i ≠ 5 → σ₂ i = Store.ofList [k, t, j, a] i := fun i h4 h5 ↦ by
      rw [hσ₂, call_fst_ne h5, g i h4]
    simp only [List.map_cons, List.map_nil, Expr.val, h5, f 0 (by omega) (by omega),
      f 1 (by omega) (by omega), f 2 (by omega) (by omega), f 3 (by omega) (by omega)]
    rw [hσ₂, call_fst_ne (by omega), v4]
    rfl
  have ic := invProg_cost seiferasParams_A_le seiferasCard seiferasFringe ht hl (idxOf_lt j) ha
  have ac := tiny_args_cost hS1 p1.2
    [.reg 0, .reg 1, .reg 4, .sub (.add (.reg 2) (.lit 1)) (.reg 5), .reg 3]
    (bp_tinyAll hS (by decide))
  simp only [List.length_cons, List.length_nil] at p1 ac
  have hc : (invProg seiferasCard.prog seiferasFringe.prog).cost [k, t, lvlOf j, idxOf j, a] ≤
      seiferasPlaceC * (k + 1) ^ 15 := ic
  have hlast := Prog.call_cost (invProg seiferasCard.prog seiferasFringe.prog)
    [.reg 0, .reg 1, .reg 4, .sub (.add (.reg 2) (.lit 1)) (.reg 5), .reg 3] 0 σ₂
  rw [args] at hlast
  unfold Prog.cost
  rw [embCore, Prog.run_seq, ← hσ₁, Prog.run_seq, ← hσ₂]
  dsimp only
  omega

end BagStage

end Uniform

end
