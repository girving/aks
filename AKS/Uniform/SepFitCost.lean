module
/-
  # Fitting the Block Separator: Costs

  `fitCore_cost`: on `[m]`, `b` the bit length of `m`, the core costs at most
  `2 T.cost [m / H] + (b + 2)(H.size + 2) + 3 smallCost (b + 2)`, at every `m`: the call, one
  comparison reading `T`'s output (whose bit length is at most `b` plus `T`'s cost,
  `Prog.size_eval_le`), and two small expressions on values below `2^(b + 2)` after the clamp.

  For a `NextPrimeProg` `P`: `fitQProg`, `fitRProg`, `fitLoProg` cost at most
  `fitC P H (b + 1)^(max P.d 2)` (`fitQProg_costLe` etc.). The selector `sepSelProg C` costs at
  most `selC C (B + 1)^2`, `B` the bit length of its largest input (`sepSelProg_costLe`).
-/

public import AKS.Uniform.SepFit
public import AKS.Uniform.ExprBound
public import AKS.Uniform.Size
public import AKS.Uniform.Append

@[expose] public section

namespace Uniform

/-! **The core** -/

theorem fitCall_cost (T : Prog) (H m : ℕ) :
    ((fitCall T H).run (Store.ofList [m])).2 =
      T.cost [m / H] + (H.size + 3 + (m.size + 1) * (H.size + 1)) := by
  rw [fitCall, Prog.run_call']
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Expr.val,
    Expr.mulCost]
  have : Store.ofList [m] 0 = m := rfl
  rw [this]; omega

theorem fitClamp_cost (T : Prog) (H m : ℕ) :
    (fitClamp.run (fitσ₁ T H m)).2 ≤ T.cost [m / H] + 4 * m.size + 9 := by
  have v0 := fitσ₁_0 T H m
  have v1 := fitσ₁_1 T H m
  have hq : (T.eval [m / H]).size ≤ m.size + T.cost [m / H] := by
    have := Prog.size_eval_le T [m / H] (m / H).size (by simp)
    have := Nat.size_le_size (Nat.div_le_self m H)
    omega
  have h2 : (m + m).size ≤ m.size + 1 := by
    rw [← Nat.two_mul]; exact size_le_succ_of_le le_rfl
  have hc : (Expr.lt (.reg 1) twoM).cost (fitσ₁ T H m) ≤ T.cost [m / H] + 4 * m.size + 6 := by
    simp only [Expr.cost, twoM, Expr.val, v0, v1, Expr.linCost]
    omega
  have hb : ∀ p : Prog, p = .skip ∨ p = .set 1 (.lit 0) → (p.run (fitσ₁ T H m)).2 ≤ 2 := by
    rintro p (rfl | rfl)
    · simp [Prog.run]
    · rw [Prog.set_cost]; rfl
  rw [fitClamp, Prog.run_ite]
  split
  · have := hb _ (.inl rfl); dsimp only; omega
  · have := hb _ (.inr rfl); dsimp only; omega

theorem clampQ_lt (T : Prog) (H m : ℕ) : clampQ T H m < 2 ^ (m.size + 1) := by
  have := Nat.lt_size_self m
  rw [Nat.pow_succ]
  unfold clampQ; split <;> omega

theorem fitσ₂_lt (T : Prog) (H m : ℕ) : ∀ i, fitσ₂ T H m i < 2 ^ (m.size + 2) := by
  have hm := Nat.lt_size_self m
  have h4 : 2 ^ (m.size + 1) ≤ 2 ^ (m.size + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine update_lt (ofList_lt ?_) ((clampQ_lt T H m).trans_le h4) 1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem rowsOf_lt (T : Prog) (H m : ℕ) : rowsOf m (clampQ T H m) < 2 ^ (m.size + 2) := by
  have hm := Nat.lt_size_self m
  have hq := clampQ_lt T H m
  have : (m + m + clampQ T H m) / (clampQ T H m + 1) ≤ m + m + clampQ T H m := Nat.div_le_self _ _
  unfold rowsOf
  rw [Nat.pow_succ, Nat.pow_succ] at *
  omega

theorem fitσ₃_lt (T : Prog) (H m : ℕ) : ∀ i, fitσ₃ T H m i < 2 ^ (m.size + 2) :=
  update_lt (fitσ₂_lt T H m) (rowsOf_lt T H m) 2

theorem fitRows_cost (T : Prog) (H m : ℕ) :
    (fitRows.run (fitσ₂ T H m)).2 ≤ smallCost (m.size + 2) + 1 := by
  rw [fitRows, Prog.set_cost]
  have := Expr.cost_le_small (by omega) (fitσ₂_lt T H m)
    (.div (.add twoM (.reg 1)) (.add (.reg 1) (.lit 1))) (by decide) (by decide)
  unfold smallCost; omega

theorem fitOff_cost (T : Prog) (H m : ℕ) :
    (fitOff.run (fitσ₃ T H m)).2 ≤ smallCost (m.size + 2) + 1 := by
  rw [fitOff, Prog.set_cost]
  have := Expr.cost_le_small (by omega) (fitσ₃_lt T H m)
    (.div (.sub (.mul (.reg 2) (.add (.reg 1) (.lit 1))) twoM) (.lit 2)) (by decide) (by decide)
  unfold smallCost; omega

/-- The core's cost, at every `m`. -/
theorem fitCore_cost (T : Prog) (H m : ℕ) :
    ((fitCore T H).run (Store.ofList [m])).2 ≤
      2 * T.cost [m / H] + (m.size + 2) * (H.size + 2) + 3 * smallCost (m.size + 2) := by
  simp only [fitCore, Prog.run_seq, fitCall_run, fitClamp_run, fitRows_run]
  have c1 := fitCall_cost T H m
  have c2 := fitClamp_cost T H m
  have c3 := fitRows_cost T H m
  have c4 := fitOff_cost T H m
  have e : (m.size + 2) * (H.size + 2) = (m.size + 1) * (H.size + 1) + m.size + H.size + 3 := by
    ring
  have hs : 4 * m.size + 20 ≤ smallCost (m.size + 2) := by unfold smallCost; nlinarith
  omega

/-- The cost of a core followed by copying one register to `0`. -/
theorem fitOut_cost (T : Prog) (H m k : ℕ) :
    (Prog.seq (fitCore T H) (.set 0 (.reg k))).cost [m] ≤
      2 * T.cost [m / H] + (m.size + 2) * (H.size + 2) + 3 * smallCost (m.size + 2) + 2 := by
  have := fitCore_cost T H m
  show ((fitCore T H).run (Store.ofList [m])).2 +
    ((Prog.set 0 (.reg k)).run ((fitCore T H).run (Store.ofList [m])).1).2 ≤ _
  rw [Prog.set_cost]
  have : (Expr.reg k).cost ((fitCore T H).run (Store.ofList [m])).1 = 1 := rfl
  omega

/-! **Polylog form** -/

/-- The constant of the fit programs' cost. -/
def fitC (P : NextPrimeProg) (H : ℕ) : ℕ := 2 * P.c + 2 * H.size + 3 * 10 ^ 7 + 4

theorem fitOut_costLe (P : NextPrimeProg) (H m k : ℕ) :
    (Prog.seq (fitCore P.prog H) (.set 0 (.reg k))).cost [m] ≤
      fitC P H * (m.size + 1) ^ max P.d 2 := by
  have h := fitOut_cost P.prog H m k
  set b := m.size
  set X := (b + 1) ^ max P.d 2
  have hP : P.prog.cost [m / H] ≤ P.c * X := by
    refine (P.cost_le _).trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.pow_le_pow_left (by have := Nat.size_le_size (Nat.div_le_self m H); omega)
      _).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have h2 : (b + 1) ^ 2 ≤ X := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h1 : b + 1 ≤ X := le_trans (by nlinarith) h2
  have hs : smallCost (b + 2) ≤ 9 * 10 ^ 6 * X := by
    unfold smallCost
    have : (b + 2 + 1) ^ 2 ≤ 9 * (b + 1) ^ 2 := by nlinarith
    nlinarith
  have hH : (b + 2) * (H.size + 2) ≤ (2 * H.size + 4) * X := by
    have : (b + 2) * (H.size + 2) ≤ (2 * (b + 1)) * (H.size + 2) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have : 2 ≤ 2 * X := by have : 1 ≤ X := Nat.one_le_pow _ _ (by omega); omega
  unfold fitC
  nlinarith

theorem fitQProg_costLe (P : NextPrimeProg) (H : ℕ) :
    CostLe (fitQProg P.prog H) (fun xs ↦ ∃ m, xs = [m]) (fitC P H) (max P.d 2) := by
  rintro _ ⟨m, rfl⟩
  have : maxIn [m] = m := by simp [maxIn]
  rw [this]; exact fitOut_costLe P H m 1

theorem fitRProg_costLe (P : NextPrimeProg) (H : ℕ) :
    CostLe (fitRProg P.prog H) (fun xs ↦ ∃ m, xs = [m]) (fitC P H) (max P.d 2) := by
  rintro _ ⟨m, rfl⟩
  have : maxIn [m] = m := by simp [maxIn]
  rw [this]; exact fitOut_costLe P H m 2

theorem fitLoProg_costLe (P : NextPrimeProg) (H : ℕ) :
    CostLe (fitLoProg P.prog H) (fun xs ↦ ∃ m, xs = [m]) (fitC P H) (max P.d 2) := by
  rintro _ ⟨m, rfl⟩
  have : maxIn [m] = m := by simp [maxIn]
  rw [this]; exact fitOut_costLe P H m 3

/-! **The selector** -/

/-- The constant of the selector's cost: `L` the bit length of its largest literal. -/
def selC (C : LPS.SepCfg) : ℕ := 3376 * ((sepSelExpr C).maxLit.size + 2) ^ 2

theorem sepSelExpr_nodes (C : LPS.SepCfg) : (sepSelExpr C).nodes = 15 := rfl

/-- The selector costs at most `selC C (B + 1)^2` on any inputs, `B` the bit length of the
    largest. -/
theorem sepSelProg_costLe (C : LPS.SepCfg) : CostLe (sepSelProg C) (fun _ ↦ True) (selC C) 2 := by
  intro xs _
  set B := (maxIn xs).size
  set L := (sepSelExpr C).maxLit.size
  set S := B + L + 1
  have hs : ∀ i, Store.ofList xs i < 2 ^ S := ofList_lt fun x hx ↦
    lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num)
      (by have := size_le_maxIn hx; omega))
  have hl : (sepSelExpr C).maxLit < 2 ^ S :=
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h := Expr.cost_le_uniform (by omega) hs (sepSelExpr C) hl
  rw [sepSelExpr_nodes] at h
  have hS : S + 1 ≤ (L + 2) * (B + 1) := by
    have : (L + 2) * (B + 1) = L * B + L + 2 * B + 2 := by ring
    omega
  have h1 : S * 15 + 1 ≤ 15 * ((L + 2) * (B + 1)) := by omega
  have h2 : (S * 15 + 1) ^ 2 ≤ (15 * ((L + 2) * (B + 1))) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : 1 ≤ (L + 2) ^ 2 * (B + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  show ((Prog.set 0 (sepSelExpr C)).run _).2 ≤ _
  rw [Prog.set_cost]
  unfold selC
  nlinarith

end Uniform

end
