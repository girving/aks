module
/-
  # The Run Merger's Programs: Cost of a State Bit

  `stateBitProg_cost`: from inputs below `2^S₀`, with `a + l + 2 ≤ S₀` and `t + 1 + D < 2^S₀`, a
  state bit costs at most `stateCost S₀`, cubic in `S₀`. Every register stays below `2^S₀`, so
  each expression costs at most `smallCost S₀` (`Expr.cost_le_small`).
-/

public import AKS.Uniform.RunsTop
public import AKS.Uniform.ExprBound

@[expose] public section

namespace Uniform

theorem tri_lt_two_pow : ∀ k, tri k < 2 ^ k
  | 0 => by simp [tri]
  | k + 1 => by
    rw [tri_succ, pow_succ]
    have := tri_lt_two_pow k
    have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    omega

theorem zerosE_val_le (σ : Store) (D t i₀ i₁ : Expr) :
    (zerosE D t i₀ i₁).val σ ≤ t.val σ + 1 + D.val σ := by
  simp only [zerosE, minE, Expr.val, Nat.sub_sub_eq_min]
  have h1 : (t.val σ + 1) / D.val σ * (min (i₁.val σ) (D.val σ) - i₀.val σ) ≤ t.val σ + 1 :=
    calc _ ≤ (t.val σ + 1) / D.val σ * D.val σ := Nat.mul_le_mul_left _ (by omega)
      _ ≤ t.val σ + 1 := Nat.div_mul_le_self _ _
  have h2 : min (min (i₁.val σ) (D.val σ)) ((t.val σ + 1) % D.val σ) - i₀.val σ ≤ D.val σ := by omega
  omega

theorem blockStart_le {x H p : ℕ} (hp : p ≤ H) : (x / (H + H) + x / (H + H)) * p ≤ x :=
  calc (x / (H + H) + x / (H + H)) * p ≤ (x / (H + H) + x / (H + H)) * H := Nat.mul_le_mul_left _ hp
    _ = x / (H + H) * (H + H) := by ring
    _ ≤ x := Nat.div_mul_le_self _ _

variable {S₀ : ℕ}

theorem sortedProg_cost (hS : 2 ≤ S₀) {xs : List ℕ} (h : ∀ x ∈ xs, x < 2 ^ S₀) :
    sortedProg.cost xs ≤ smallCost S₀ + 1 := by
  simp only [Prog.cost, sortedProg, Prog.run_set]
  have := Expr.cost_le_small hS (ofList_lt h) sortedOut (by decide) (by decide)
  unfold smallCost at *; omega

theorem midProg_cost (hS : 2 ≤ S₀) {D t H p S s : ℕ} (h : ∀ x ∈ [D, t, H, p, S, s], x < 2 ^ S₀)
    (hp : p ≤ H) (htD : t + 1 + D < 2 ^ S₀) :
    midProg.cost [D, t, H, p, S, s] ≤ 5 * (smallCost S₀ + 1) := by
  have hσ := ofList_lt h
  have hs : s < 2 ^ S₀ := h s (by simp)
  simp only [Prog.cost, midProg, Prog.run_seq, Prog.run_set]
  set σ := Store.ofList [D, t, H, p, S, s]
  set σ₁ := Function.update σ 6 ((Expr.mod (.reg 5) (.add (.reg 2) (.reg 2))).val σ)
  have h₁ : ∀ i, σ₁ i < 2 ^ S₀ := update_lt hσ (by
    simp only [Expr.val]; exact lt_of_le_of_lt (Nat.mod_le _ _) hs) 6
  set σ₂ := Function.update σ₁ 7 ((Expr.mul (.add (.div (.reg 5) (.add (.reg 2) (.reg 2)))
      (.div (.reg 5) (.add (.reg 2) (.reg 2)))) (.reg 3)).val σ₁)
  have h₂ : ∀ i, σ₂ i < 2 ^ S₀ := update_lt h₁ (by
    simp only [Expr.val]
    exact lt_of_le_of_lt (blockStart_le (x := σ₁ 5) (show σ₁ 3 ≤ σ₁ 2 from hp)) hs) 7
  set σ₃ := Function.update σ₂ 8 ((zerosE (.reg 0) (.reg 1) (.reg 7) (.add (.reg 7) (.reg 3))).val σ₂)
  have h₃ : ∀ i, σ₃ i < 2 ^ S₀ := update_lt h₂
    (lt_of_le_of_lt (zerosE_val_le σ₂ (.reg 0) (.reg 1) _ _) (show σ₂ 1 + 1 + σ₂ 0 < 2 ^ S₀ from htD)) 8
  set σ₄ := Function.update σ₃ 9 ((zerosE (.reg 0) (.reg 1) (.add (.reg 7) (.reg 3))
      (.add (.add (.reg 7) (.reg 3)) (.reg 3))).val σ₃)
  have h₄ : ∀ i, σ₄ i < 2 ^ S₀ := update_lt h₃
    (lt_of_le_of_lt (zerosE_val_le σ₃ (.reg 0) (.reg 1) _ _) (show σ₃ 1 + 1 + σ₃ 0 < 2 ^ S₀ from htD)) 9
  have c1 := Expr.cost_le_small hS hσ (.mod (.reg 5) (.add (.reg 2) (.reg 2))) (by decide) (by decide)
  have c2 := Expr.cost_le_small hS h₁ (.mul (.add (.div (.reg 5) (.add (.reg 2) (.reg 2)))
      (.div (.reg 5) (.add (.reg 2) (.reg 2)))) (.reg 3)) (by decide) (by decide)
  have c3 := Expr.cost_le_small hS h₂ (zerosE (.reg 0) (.reg 1) (.reg 7) (.add (.reg 7) (.reg 3)))
    (by decide) (by decide)
  have c4 := Expr.cost_le_small hS h₃ (zerosE (.reg 0) (.reg 1) (.add (.reg 7) (.reg 3))
      (.add (.add (.reg 7) (.reg 3)) (.reg 3))) (by decide) (by decide)
  have c5 := Expr.cost_le_small hS h₄ midOut (by decide) (by decide)
  unfold smallCost at *
  omega

/-- The cost bound of a state bit. -/
def stateCost (S₀ : ℕ) : ℕ :=
  (S₀ + 1) * (14 * (S₀ + 1) ^ 2 + 1) + 24 * (S₀ + 3) ^ 3 + 20 * smallCost S₀ + 30

theorem lt_two_pow_of_lt {x S : ℕ} (h : x < S) : x < 2 ^ S := lt_trans h Nat.lt_two_pow_self

theorem pow2Prog_cost_le {e S₀ : ℕ} (h : e ≤ S₀) : pow2Prog.cost [e] ≤ 8 * (S₀ + 3) ^ 3 :=
  (pow2Prog_cost e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

variable {a l : ℕ}

theorem stateBitProg_cost (hS : 2 ≤ S₀) {D t τ s : ℕ} (hin : ∀ x ∈ [D, t, a, l, τ, s], x < 2 ^ S₀)
    (hal : a + l + 2 ≤ S₀) (hτ : τ < (runsMasks a l).length) (htD : t + 1 + D < 2 ^ S₀) :
    stateBitProg.cost [D, t, a, l, τ, s] ≤ stateCost S₀ := by
  obtain ⟨ha, -, -, -⟩ := stage_facts hτ
  have hτ' : tri a + τ < tri (a + l) := by rw [length_runsMasks] at hτ; omega
  have htri : tri (a + l) < 2 ^ S₀ :=
    lt_of_lt_of_le (tri_lt_two_pow _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hσ := ofList_lt hin
  simp only [Prog.cost, stateBitProg, Prog.run_seq]
  set g := stage (a + l) (tri a + τ)
  have hg : g ≤ a + l := stage_le _ _
  set e := tri a + τ - tri g
  set σ := Store.ofList [D, t, a, l, τ, s]
  set σ₁ := Function.update σ 6 g
  set σ₂ := Function.update σ₁ 7 e
  set σ₃ := Function.update σ₂ 8 (2 ^ g)
  set σ₄ := Function.update σ₃ 9 (2 ^ (g - a))
  have e1 : ((Prog.call stageProg [.add (.reg 2) (.reg 3), .add (triE (.reg 2)) (.reg 4)] 6).run σ).1
      = σ₁ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val, triE_val]
    rw [stageProg_eval]; rfl
  have e2 : ((Prog.set 7 (.sub (.add (triE (.reg 2)) (.reg 4)) (triE (.reg 6)))).run σ₁).1 = σ₂ := by
    simp only [Prog.run_set, Expr.val, triE_val]
    rfl
  have e3 : ((Prog.call pow2Prog [.reg 6] 8).run σ₂).1 = σ₃ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val]
    rw [show σ₂ 6 = g by simp [σ₂, σ₁], pow2Prog_eval]
  have e4 : ((Prog.call pow2Prog [.sub (.reg 6) (.reg 2)] 9).run σ₃).1 = σ₄ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val]
    rw [show σ₃ 6 = g by simp [σ₃, σ₂, σ₁], show σ₃ 2 = a by simp [σ₃, σ₂, σ₁, σ, Store.ofList],
      pow2Prog_eval]
  have hgS : 2 ^ (g + 1) < 2 ^ S₀ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2g : 2 ^ g ≤ 2 ^ (g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2ga : 2 ^ (g - a) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₁ : ∀ i, σ₁ i < 2 ^ S₀ := update_lt hσ (lt_two_pow_of_lt (by omega)) 6
  have h₂ : ∀ i, σ₂ i < 2 ^ S₀ := update_lt h₁ (by omega) 7
  have h₃ : ∀ i, σ₃ i < 2 ^ S₀ := update_lt h₂ (by omega) 8
  have h₄ : ∀ i, σ₄ i < 2 ^ S₀ := update_lt h₃ (by omega) 9
  rw [e1, e2, e3, e4]
  -- the stage
  have c1 : ((Prog.call stageProg [.add (.reg 2) (.reg 3), .add (triE (.reg 2)) (.reg 4)] 6).run
      σ).2 ≤ (S₀ + 1) * (14 * (S₀ + 1) ^ 2 + 1) + 4 + 2 * smallCost S₀ + 1 := by
    rw [Prog.call_cost]
    have ha := args_cost_le hS hσ [.add (.reg 2) (.reg 3), .add (triE (.reg 2)) (.reg 4)]
      (by decide)
    simp only [List.map_cons, List.map_nil, Expr.val, triE_val, List.length_cons,
      List.length_nil] at ha ⊢
    have hc := stageProg_cost (S := S₀) (k := σ 2 + σ 3) (τ := tri (σ 2) + σ 4)
      (show tri a + τ < 2 ^ S₀ by omega) htri (lt_two_pow_of_lt (by show a + l < S₀; omega))
    have : (σ 2 + σ 3 + 1) * (14 * (S₀ + 1) ^ 2 + 1) ≤ (S₀ + 1) * (14 * (S₀ + 1) ^ 2 + 1) :=
      Nat.mul_le_mul_right _ (by show a + l + 1 ≤ S₀ + 1; omega)
    omega
  have c2 : ((Prog.set 7 (.sub (.add (triE (.reg 2)) (.reg 4)) (triE (.reg 6)))).run σ₁).2 ≤
      smallCost S₀ + 1 := by
    rw [Prog.set_cost]
    have := Expr.cost_le_small hS h₁ (.sub (.add (triE (.reg 2)) (.reg 4)) (triE (.reg 6)))
      (by decide) (by decide)
    unfold smallCost; omega
  have c3 : ((Prog.call pow2Prog [.reg 6] 8).run σ₂).2 ≤ 8 * (S₀ + 3) ^ 3 + smallCost S₀ + 1 := by
    rw [Prog.call_cost]
    have ha := args_cost_le hS h₂ [.reg 6] (by decide)
    simp only [List.map_cons, List.map_nil, Expr.val, List.length_cons, List.length_nil] at ha ⊢
    have := pow2Prog_cost_le (S₀ := S₀) (show σ₂ 6 ≤ S₀ by simp [σ₂, σ₁]; omega)
    omega
  have c4 : ((Prog.call pow2Prog [.sub (.reg 6) (.reg 2)] 9).run σ₃).2 ≤
      8 * (S₀ + 3) ^ 3 + smallCost S₀ + 1 := by
    rw [Prog.call_cost]
    have ha := args_cost_le hS h₃ [.sub (.reg 6) (.reg 2)] (by decide)
    simp only [List.map_cons, List.map_nil, Expr.val, List.length_cons, List.length_nil] at ha ⊢
    have := pow2Prog_cost_le (S₀ := S₀) (show σ₃ 6 - σ₃ 2 ≤ S₀ by simp [σ₃, σ₂, σ₁]; omega)
    omega
  -- the branch
  have w0 : σ₄ 0 = D := by simp [σ₄, σ₃, σ₂, σ₁, σ, Store.ofList]
  have w1 : σ₄ 1 = t := by simp [σ₄, σ₃, σ₂, σ₁, σ, Store.ofList]
  have c5 : ((Prog.ite (.eq (.reg 7) (.lit 0))
      (.call sortedProg [.reg 0, .reg 1, .reg 8, .reg 9, .reg 5] 0)
      (.seq (.call pow2Prog [.sub (.add (.reg 6) (.lit 1)) (.reg 7)] 10)
        (.call midProg [.reg 0, .reg 1, .reg 8, .reg 9, .reg 10, .reg 5] 0))).run σ₄).2 ≤
      8 * (S₀ + 3) ^ 3 + 13 * smallCost S₀ + 8 := by
    rw [Prog.run_ite]
    have hc := Expr.cost_le_small hS h₄ (.eq (.reg 7) (.lit 0)) (by decide) (by decide)
    rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at hc
    have hc' : (if Expr.val σ₄ (.eq (.reg 7) (.lit 0)) ≠ 0 then
        (Prog.call sortedProg [.reg 0, .reg 1, .reg 8, .reg 9, .reg 5] 0).run σ₄ else
        (Prog.seq (.call pow2Prog [.sub (.add (.reg 6) (.lit 1)) (.reg 7)] 10)
          (.call midProg [.reg 0, .reg 1, .reg 8, .reg 9, .reg 10, .reg 5] 0)).run σ₄).2 ≤
        8 * (S₀ + 3) ^ 3 + 12 * smallCost S₀ + 7 := by
      split
      · rw [Prog.call_cost]
        have ha := args_cost_le hS h₄ [.reg 0, .reg 1, .reg 8, .reg 9, .reg 5] (by decide)
        simp only [List.map_cons, List.map_nil, Expr.val, List.length_cons, List.length_nil] at ha ⊢
        have hp := sortedProg_cost hS (xs := [σ₄ 0, σ₄ 1, σ₄ 8, σ₄ 9, σ₄ 5]) (by simp [h₄])
        omega
      · simp only [Prog.run_seq]
        set σ₅ := ((Prog.call pow2Prog [.sub (.add (.reg 6) (.lit 1)) (.reg 7)] 10).run σ₄).1
        have e5 : σ₅ = Function.update σ₄ 10 (2 ^ (σ₄ 6 + 1 - σ₄ 7)) := by
          simp only [σ₅, Prog.run_call', List.map_cons, List.map_nil, Expr.val, pow2Prog_eval]
        have h6 : σ₄ 6 = g := by simp [σ₄, σ₃, σ₂, σ₁]
        have h₅ : ∀ i, σ₅ i < 2 ^ S₀ := by
          rw [e5]
          exact update_lt h₄ (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hgS) 10
        have c6 : ((Prog.call pow2Prog [.sub (.add (.reg 6) (.lit 1)) (.reg 7)] 10).run σ₄).2 ≤
            8 * (S₀ + 3) ^ 3 + smallCost S₀ + 1 := by
          rw [Prog.call_cost]
          have ha := args_cost_le hS h₄ [.sub (.add (.reg 6) (.lit 1)) (.reg 7)] (by decide)
          simp only [List.map_cons, List.map_nil, Expr.val, List.length_cons, List.length_nil] at ha ⊢
          have := pow2Prog_cost_le (S₀ := S₀) (show σ₄ 6 + 1 - σ₄ 7 ≤ S₀ by omega)
          omega
        have c7 : ((Prog.call midProg [.reg 0, .reg 1, .reg 8, .reg 9, .reg 10, .reg 5] 0).run σ₅).2 ≤
            5 * (smallCost S₀ + 1) + 6 * smallCost S₀ + 1 := by
          rw [Prog.call_cost]
          have ha := args_cost_le hS h₅ [.reg 0, .reg 1, .reg 8, .reg 9, .reg 10, .reg 5] (by decide)
          simp only [List.map_cons, List.map_nil, Expr.val, List.length_cons, List.length_nil] at ha ⊢
          have x : ∀ i, i ≠ 10 → σ₅ i = σ₄ i := fun i hi ↦ by rw [e5]; simp [hi]
          have hp := midProg_cost hS (D := σ₅ 0) (t := σ₅ 1) (H := σ₅ 8) (p := σ₅ 9) (S := σ₅ 10)
            (s := σ₅ 5) (by simp [h₅])
            (by rw [x 8 (by omega), x 9 (by omega)]; simpa [σ₄, σ₃] using h2ga)
            (by rw [x 1 (by omega), x 0 (by omega), w0, w1]; exact htD)
          omega
        omega
    omega
  unfold stateCost
  omega

end Uniform

end
