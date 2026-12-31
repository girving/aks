module
/-
  # The Bag Placement Oracle: Costs of `mProg`, `stepProg`, `aProg`, `nProg`

  In units of `placeU CP FP k` (`BagPlaceCost.lean`): `mProg_cost` (`48`), `stepProg_cost`
  (`128`), `aProg_cost` (`512 (k + 1)`), `nProg_cost` (`16 (k + 2)`).
-/

public import AKS.Uniform.BagPlaceCost

@[expose] public section

namespace Uniform

namespace BagPlace

variable {p : Params} (hA : p.A ≤ 16) (CP : CardProg p) (FP : FringeProg p)

theorem tab_lt {k x : ℕ} (h : x ≤ placeW k) : x < 2 ^ placeS k := lt_placeS (le_placeW h)

theorem bnd5 {S a b c d e : ℕ} (ha : a < 2 ^ S) (hb : b < 2 ^ S) (hc : c < 2 ^ S) (hd : d < 2 ^ S)
    (he : e < 2 ^ S) : Bnd S (Store.ofList [a, b, c, d, e]) := bnd_ofList (by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl) <;> assumption)

include hA in
theorem mProg_cost {k t l : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) :
    (mProg CP.prog FP.prog).cost [k, t, l] ≤ 48 * placeU CP FP k := by
  have hS := two_le_placeS k
  have hb : Bnd (placeS k) (Store.ofList [k, t, l]) :=
    bnd3 (small_lt (by omega)) (small_lt ht) (small_lt (by omega))
  have hsc := sc_le_placeU CP FP k
  have h1 := one_le_placeU CP FP k
  have e1 : mArgs.map (·.val (Store.ofList [k, t, l])) = [k, t - 1, l + 1] := by
    simp [mArgs, Expr.val, Store.ofList]
  have c1 := call_step (by omega) hb (P := topProg CP.prog FP.prog) (args := mArgs) (dst := 3)
    (C := 18 * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e1]; exact topProg_cost hA CP FP (by omega) (by omega))
    (by rw [e1, topProg_eval]; exact tab_lt ((bagTop_le _ _).trans (pow_le_placeW k)))
  set σ₁ := ((Prog.call (topProg CP.prog FP.prog) mArgs 3).run (Store.ofList [k, t, l])).1
    with hσ₁
  have e2 : mArgs.map (·.val σ₁) = [k, t - 1, l + 1] := by
    simp [hσ₁, mArgs, Expr.val, Prog.run_call', Store.ofList]
  have c2 := call_step (by omega) c1.2 (P := fProg CP.prog FP.prog) (args := mArgs) (dst := 4)
    (C := 18 * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e2]; exact fProg_cost hA CP FP (by omega) (by omega))
    (by rw [e2, fProg_eval]; exact bagF_lt hA k _ _)
  set σ₂ := ((Prog.call (fProg CP.prog FP.prog) mArgs 4).run σ₁).1 with hσ₂
  have v : Expr.val σ₂ (.add (.reg 3) (.reg 4)) = bagM p k t l := by
    simp [hσ₂, hσ₁, mArgs, Expr.val, Prog.run_call', Store.ofList, topProg_eval, fProg_eval, bagM]
  have c3 := set_step (i := 0) (by omega) c2.2 (bp_tiny hS (e := .add (.reg 3) (.reg 4)) (by decide))
    (by rw [v]; exact bagM_lt hA k t l)
  rw [Prog.cost, mProg, Prog.run_seq, Prog.run_seq, ← hσ₁, ← hσ₂]
  have := c1.1; have := c2.1; have := c3.1
  simp only [mArgs, List.length_cons, List.length_nil] at *
  omega

include hA in
theorem aStep_lt {k v j b a : ℕ} (hj : j + 1 ≤ k) (hb1 : b ≤ 1) (ha : a ≤ (j + 1) * placeW k) :
    aStep p k v j b a < 2 ^ placeS k := by
  have := aStep_le (k := k) hA v j hb1 a
  apply lt_placeS
  have : (j + 1) * placeW k + placeW k ≤ (k + 1) * placeW k := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  unfold placeW at *; omega

include hA in
theorem stepProg_cost {k v j b a : ℕ} (hv : v ≤ 3 * k + 3) (hj : j + 1 ≤ k) (hb1 : b ≤ 1)
    (ha : a ≤ (j + 1) * placeW k) :
    (stepProg CP.prog FP.prog).cost [k, v, j, b, a] ≤ 128 * placeU CP FP k := by
  have hS := two_le_placeS k
  have hW := placeW_bound k
  have haW : a < 2 ^ placeS k := lt_of_le_of_lt (ha.trans (Nat.mul_le_mul_right _ (by omega))) hW
  have hb : Bnd (placeS k) (Store.ofList [k, v, j, b, a]) :=
    bnd5 (small_lt (by omega)) (small_lt hv) (small_lt (by omega)) (small_lt (by omega)) haW
  have hsc := sc_le_placeU CP FP k
  have h1 := one_le_placeU CP FP k
  have e0 : args3.map (·.val (Store.ofList [k, v, j, b, a])) = [k, v, j] := rfl
  have c1 := call_step (by omega) hb (P := mProg CP.prog FP.prog) (args := args3) (dst := 5)
    (C := 48 * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e0]; exact mProg_cost hA CP FP hv (by omega))
    (by rw [e0, mProg_eval]; exact bagM_lt hA k _ _)
  set σ₁ := ((Prog.call (mProg CP.prog FP.prog) args3 5).run (Store.ofList [k, v, j, b, a])).1
    with hσ₁
  have e1 : args3.map (·.val σ₁) = [k, v, j] := by
    rw [map_args3]; simp [hσ₁, Prog.run_call', Store.ofList]
  have c2 := call_step (by omega) c1.2 (P := fProg CP.prog FP.prog) (args := args3) (dst := 6)
    (C := 18 * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e1]; exact fProg_cost hA CP FP hv (by omega))
    (by rw [e1, fProg_eval]; exact bagF_lt hA k _ _)
  set σ₂ := ((Prog.call (fProg CP.prog FP.prog) args3 6).run σ₁).1 with hσ₂
  have e2 : args3.map (·.val σ₂) = [k, v, j] := by
    rw [map_args3]; simp [hσ₂, hσ₁, Prog.run_call', Store.ofList]
  have c3 := call_step (by omega) c2.2 (P := hProg CP.prog FP.prog) (args := args3) (dst := 7)
    (C := 18 * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e2]; exact hProg_cost hA CP FP hv (by omega))
    (by rw [e2, hProg_eval]; exact tab_lt ((bagH_le _ _).trans (pow_le_placeW k)))
  set σ₃ := ((Prog.call (hProg CP.prog FP.prog) args3 7).run σ₂).1 with hσ₃
  have e3 : ([.reg 0, .reg 1, .add (.reg 2) (.lit 2)] : List Expr).map (·.val σ₃) =
      [k, v, j + 2] := by
    simp [hσ₃, hσ₂, hσ₁, Expr.val, Prog.run_call', Store.ofList]
  have c4 := call_step (by omega) c3.2 (P := fProg CP.prog FP.prog)
    (args := [.reg 0, .reg 1, .add (.reg 2) (.lit 2)]) (dst := 8)
    (C := 18 * placeU CP FP k) (bp_tinyAll hS (by decide))
    (by rw [e3]; exact fProg_cost hA CP FP hv (by omega))
    (by rw [e3, fProg_eval]; exact bagF_lt hA k _ _)
  set σ₄ := ((Prog.call (fProg CP.prog FP.prog) [.reg 0, .reg 1, .add (.reg 2) (.lit 2)] 8).run
    σ₃).1 with hσ₄
  have va : aE.val σ₄ = aStep p k v j b a := by
    simp [hσ₄, hσ₃, hσ₂, hσ₁, aE, args3, Expr.val, Prog.run_call', Store.ofList, mProg_eval,
      fProg_eval, hProg_eval, aStep]
  have c5 := set_step (i := 0) (by omega) c4.2 (bp_tiny hS (e := aE) (by decide))
    (by rw [va]; exact aStep_lt hA hj hb1 ha)
  rw [Prog.cost, stepProg, Prog.run_seq, Prog.run_seq, Prog.run_seq, Prog.run_seq, ← hσ₁, ← hσ₂,
    ← hσ₃, ← hσ₄]
  have := c1.1; have := c2.1; have := c3.1; have := c4.1; have := c5.1
  simp only [args3, List.length_cons, List.length_nil] at *
  omega

/-! **`aProg`** -/

include hA in
theorem aBody_step {k t l x j : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) (hj : j < l) {s : Store}
    (h : AInv p k t l x j s) (hb : Bnd (placeS k) s) :
    ((aBody CP.prog FP.prog).run s).2 ≤ 160 * placeU CP FP k ∧
      Bnd (placeS k) ((aBody CP.prog FP.prog).run s).1 := by
  have hS := two_le_placeS k
  have hsc := sc_le_placeU CP FP k
  have h1 := one_le_placeU CP FP k
  obtain ⟨h0, h1', h2, h3, h4, h5, h6⟩ := h
  have d1 := set_step (i := 5) (by omega) hb (bp_tiny hS (e := .div (.reg 5) (.lit 2)) (by decide))
    (lt_of_le_of_lt (Nat.div_le_self _ _) (hb 5))
  set τ₁ := ((Prog.set 5 (.div (.reg 5) (.lit 2))).run s).1 with hτ₁
  have d2 := set_step (i := 7) (by omega) d1.2
    (bp_tiny hS (e := .mod (.div (.reg 3) (.reg 5)) (.lit 2)) (by decide))
    (by
      simp only [Expr.val]
      have h4 : 2 ^ 2 ≤ 2 ^ placeS k := Nat.pow_le_pow_right (by norm_num) hS
      have := Nat.mod_lt (τ₁ 3 / τ₁ 5) (show 0 < 2 by norm_num)
      omega)
  set τ₂ := ((Prog.set 7 (.mod (.div (.reg 3) (.reg 5)) (.lit 2))).run τ₁).1 with hτ₂
  have hbit : τ₂ 7 ≤ 1 := by
    have : τ₂ 7 = Expr.val τ₁ (.mod (.div (.reg 3) (.reg 5)) (.lit 2)) := by simp [hτ₂]
    rw [this]; simp only [Expr.val]; omega
  have e : ([.reg 0, vE, .reg 4, .reg 7, .reg 6] : List Expr).map (·.val τ₂) =
      [k, t - (l - j), j, τ₂ 7, bagA p k (t - (l - j)) j (x / 2 ^ (l - j))] := by
    simp [hτ₂, hτ₁, vE, Expr.val, h0, h1', h2, h4, h6]
  have ha := bagA_le (k := k) hA (t - (l - j)) j (x / 2 ^ (l - j))
  have d3 := call_step (by omega) d2.2 (P := stepProg CP.prog FP.prog)
    (args := [.reg 0, vE, .reg 4, .reg 7, .reg 6]) (dst := 6) (C := 128 * placeU CP FP k)
    (bp_tinyAll hS (by decide))
    (by rw [e]; exact stepProg_cost hA CP FP (by omega) (by omega) hbit ha)
    (by rw [e, stepProg_eval]; exact aStep_lt hA (by omega) hbit ha)
  set τ₃ := ((Prog.call (stepProg CP.prog FP.prog) [.reg 0, vE, .reg 4, .reg 7, .reg 6] 6).run
    τ₂).1 with hτ₃
  have g4 : τ₃ 4 = j := by simp [hτ₃, hτ₂, hτ₁, Prog.run_call', h4]
  have d4 := set_step (i := 4) (by omega) d3.2 (bp_tiny hS (e := .add (.reg 4) (.lit 1)) (by decide))
    (by simp only [Expr.val, g4]; exact small_lt (by omega))
  rw [aBody, Prog.run_seq, Prog.run_seq, Prog.run_seq, ← hτ₁, ← hτ₂, ← hτ₃]
  refine ⟨?_, d4.2⟩
  have := d1.1; have := d2.1; have := d3.1; have := d4.1
  simp only [List.length_cons, List.length_nil] at *
  omega

end BagPlace

end Uniform

end
