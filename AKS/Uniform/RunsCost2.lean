module
/-
  # The Run Merger's Programs: Cost of Following a Label

  `posBody_cost`: one layer of `posValProg` costs at most `posCost S₀` and keeps every register
  below `2^S₀`; `posValProg_cost`: the whole loop, at most `τ ≤ (S₀ + 1)^2` layers.
-/

public import AKS.Uniform.RunsCost

@[expose] public section

namespace Uniform

variable {S₀ a l : ℕ}

theorem mul_succ_lt_two_pow (k : ℕ) : k * (k + 1) < 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have e : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by rw [pow_succ]; ring
    have h3 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    rw [e, h2]; omega

/-- The cost bound of the bitonic partner on `2^(a + l)` slots, for `a + l ≤ S₀`. -/
def bitonicCost (S₀ : ℕ) : ℕ :=
  (S₀ + 1) * (14 * (S₀ + 1) ^ 2 + 1) + 8 * (S₀ + 4) ^ 3 + 40 * (S₀ + 1) ^ 2 + 20

theorem bitonicPartnerProg_cost_le {N u τ : ℕ} (hal : a + l + 2 ≤ S₀)
    (hN : N = 2 ^ (a + l)) (hu : u < 2 ^ (a + l)) (hτ : τ < 2 ^ S₀) :
    bitonicPartnerProg.cost [N, u, τ] ≤ bitonicCost S₀ := by
  have hNS : 2 ^ (a + l + 2) ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) hal
  have h4 : 4 ≤ 2 ^ S₀ := le_trans (by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (a + l + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)) hNS
  have hp : 2 ^ (a + l + 2) = 4 * 2 ^ (a + l) := by rw [pow_add]; ring
  have hk := mul_succ_lt_two_pow (a + l)
  subst hN
  have h := bitonicPartnerProg_cost (S := S₀) (n := 2 ^ (a + l)) (w := u) (τ := τ) (by omega) hτ
    (by omega) (by rw [size_two_pow_sub_one]; omega)
    (by rw [size_two_pow_sub_one, pow_succ]; omega)
  rw [size_two_pow_sub_one] at h
  unfold bitonicCost
  have e1 : (a + l + 1) * (14 * (S₀ + 1) ^ 2 + 1) ≤ (S₀ + 1) * (14 * (S₀ + 1) ^ 2 + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have e2 : 8 * (a + l + 4) ^ 3 ≤ 8 * (S₀ + 4) ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  omega

/-- The cost bound of one layer of `posValProg`. -/
def posCost (S₀ : ℕ) : ℕ := bitonicCost S₀ + 2 * stateCost S₀ + 20 * smallCost S₀ + 20

theorem stayE_le (σ : Store) (h10 : σ 10 ≤ 1) : stayE.val σ ≤ 2 := by
  simp only [stayE, Expr.val]
  by_cases h : σ 6 < σ 9
  · simp [h]; omega
  · by_cases h' : 0 < σ 4
    · simp [h, h']; omega
    · simp [h, h']

theorem posBody_cost (hS : 2 ≤ S₀) (hal : a + l + 2 ≤ S₀) {D N r τ j : ℕ} (hN : N = 2 ^ (a + l))
    (hj : j < (runsMasks a l).length) (hu : posVal D a l r j < 2 ^ (a + l))
    (hrD : r + 1 + D < 2 ^ S₀) {σ : Store} (h : PosInv D a l N r τ j σ) (hσ : ∀ i, σ i < 2 ^ S₀) :
    (posBody.run σ).2 ≤ posCost S₀ ∧ ∀ i, (posBody.run σ).1 i < 2 ^ S₀ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8⟩ := h
  have hNS : 2 ^ (a + l + 2) ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) hal
  have hp : 2 ^ (a + l + 2) = 4 * 2 ^ (a + l) := by rw [pow_add]; ring
  have htj : tri a + j < 2 ^ S₀ := by
    have : tri a + j < tri (a + l) := by rw [length_runsMasks] at hj; omega
    have := tri_lt_two_pow (a + l)
    omega
  set u := posVal D a l r j
  set v := u ^^^ mergeMask a l j
  have hv : v < 2 ^ (a + l) := Nat.xor_lt_two_pow hu (mergeMask_lt hj)
  set b₁ := stateBit D r a l j v
  set b₀ := stateBit D (r - 1) a l j v
  set σ₁ := Function.update σ 9 (v + 1)
  set σ₂ := Function.update σ₁ 9 v
  set σ₃ := Function.update σ₂ 10 b₁.toNat
  set σ₄ := Function.update σ₃ 11 b₀.toNat
  have e1 : ((Prog.call bitonicPartnerProg [.reg 3, .reg 6, .add (triE (.reg 1)) (.reg 8)] 9).run
      σ).1 = σ₁ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val, triE_val, h1, h3, h6, h8]
    rw [bitonicPartnerProg_eval, hN, size_two_pow_sub_one, bitonicPartnerVal_runs hj ⟨u, hu⟩]
  have e2 : ((Prog.set 9 (.sub (.reg 9) (.lit 1))).run σ₁).1 = σ₂ := by
    simp only [Prog.run_set, Expr.val]
    rw [show σ₁ 9 = v + 1 by simp [σ₁], Nat.add_sub_cancel]
  have q : ∀ i, i ≠ 9 → σ₂ i = σ i := fun i hi ↦ by simp [σ₂, σ₁, hi]
  have e3 : ((Prog.call stateBitProg [.reg 0, .reg 4, .reg 1, .reg 2, .reg 8, .reg 9] 10).run
      σ₂).1 = σ₃ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val, q 0 (by omega), q 4 (by omega),
      q 1 (by omega), q 2 (by omega), q 8 (by omega), h0, h4, h1, h2, h8,
      show σ₂ 9 = v by simp [σ₂]]
    rw [stateBitProg_eval _ hj]
  have q' : ∀ i, i ≠ 9 → i ≠ 10 → σ₃ i = σ i := fun i h9 h10 ↦ by simp [σ₃, h10, q i h9]
  have e4 : ((Prog.call stateBitProg [.reg 0, .sub (.reg 4) (.lit 1), .reg 1, .reg 2, .reg 8, .reg 9]
      11).run σ₃).1 = σ₄ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val, q' 0 (by omega) (by omega),
      q' 4 (by omega) (by omega), q' 1 (by omega) (by omega), q' 2 (by omega) (by omega),
      q' 8 (by omega) (by omega), h0, h4, h1, h2, h8,
      show σ₃ 9 = v by simp [σ₃, σ₂]]
    rw [stateBitProg_eval _ hj]
  have hb₁ : b₁.toNat ≤ 1 := by cases b₁ <;> simp
  have hb₀ : b₀.toNat ≤ 1 := by cases b₀ <;> simp
  have hσ₁ : ∀ i, σ₁ i < 2 ^ S₀ := update_lt hσ (by omega) 9
  have hσ₂ : ∀ i, σ₂ i < 2 ^ S₀ := update_lt hσ₁ (by omega) 9
  have hσ₃ : ∀ i, σ₃ i < 2 ^ S₀ := update_lt hσ₂ (by omega) 10
  have hσ₄ : ∀ i, σ₄ i < 2 ^ S₀ := update_lt hσ₃ (by omega) 11
  -- costs of the four calls and sets
  have c1 : ((Prog.call bitonicPartnerProg [.reg 3, .reg 6, .add (triE (.reg 1)) (.reg 8)] 9).run
      σ).2 ≤ bitonicCost S₀ + 3 * smallCost S₀ + 1 := by
    rw [Prog.call_cost]
    have ha := args_cost_le hS hσ [.reg 3, .reg 6, .add (triE (.reg 1)) (.reg 8)] (by decide)
    simp only [List.map_cons, List.map_nil, Expr.val, triE_val, List.length_cons,
      List.length_nil, h1, h3, h6, h8] at ha ⊢
    have := bitonicPartnerProg_cost_le hal hN hu htj
    omega
  have c2 : ((Prog.set 9 (.sub (.reg 9) (.lit 1))).run σ₁).2 ≤ smallCost S₀ + 1 := by
    rw [Prog.set_cost]
    have := Expr.cost_le_small hS hσ₁ (.sub (.reg 9) (.lit 1)) (by decide) (by decide)
    unfold smallCost; omega
  have hin : ∀ t, t ≤ r → ∀ x ∈ [D, t, a, l, j, v], x < 2 ^ S₀ := by
    intro t ht x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · rw [← h1]; exact hσ 1
    · rw [← h2]; exact hσ 2
    · omega
    · omega
  have c3 : ((Prog.call stateBitProg [.reg 0, .reg 4, .reg 1, .reg 2, .reg 8, .reg 9] 10).run
      σ₂).2 ≤ stateCost S₀ + 6 * smallCost S₀ + 1 := by
    rw [Prog.call_cost]
    have ha := args_cost_le hS hσ₂ [.reg 0, .reg 4, .reg 1, .reg 2, .reg 8, .reg 9] (by decide)
    simp only [List.map_cons, List.map_nil, Expr.val, List.length_cons, List.length_nil,
      q 0 (by omega), q 4 (by omega), q 1 (by omega), q 2 (by omega), q 8 (by omega),
      h0, h4, h1, h2, h8, show σ₂ 9 = v by simp [σ₂]] at ha ⊢
    have := stateBitProg_cost hS (hin r le_rfl) hal hj hrD
    omega
  have c4 : ((Prog.call stateBitProg [.reg 0, .sub (.reg 4) (.lit 1), .reg 1, .reg 2, .reg 8,
      .reg 9] 11).run σ₃).2 ≤ stateCost S₀ + 6 * smallCost S₀ + 1 := by
    rw [Prog.call_cost]
    have ha := args_cost_le hS hσ₃ [.reg 0, .sub (.reg 4) (.lit 1), .reg 1, .reg 2, .reg 8, .reg 9]
      (by decide)
    simp only [List.map_cons, List.map_nil, Expr.val, List.length_cons, List.length_nil,
      q' 0 (by omega) (by omega), q' 4 (by omega) (by omega), q' 1 (by omega) (by omega),
      q' 2 (by omega) (by omega), q' 8 (by omega) (by omega), h0, h4, h1, h2, h8,
      show σ₃ 9 = v by simp [σ₃, σ₂]] at ha ⊢
    have := stateBitProg_cost hS (hin (r - 1) (by omega)) hal hj (by omega)
    omega
  -- the rest: whether the label stays, the move, the next layer
  have h10 : σ₄ 10 ≤ 1 := by simp [σ₄, σ₃, hb₁]
  set σ₅ := Function.update σ₄ 12 (stayE.val σ₄)
  have hσ₅ : ∀ i, σ₅ i < 2 ^ S₀ := update_lt hσ₄ (by have := stayE_le σ₄ h10; have := hσ 0; omega) 12
  have c5 := Expr.cost_le_small hS hσ₄ stayE (by decide) (by decide)
  have c6 := Expr.cost_le_small hS hσ₅ (.reg 12) (by decide) (by decide)
  rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at c5 c6
  set σ₆ := ((Prog.ite (.reg 12) .skip (.set 6 (.reg 9))).run σ₅).1
  have hσ₆ : ∀ i, σ₆ i < 2 ^ S₀ := by
    intro i
    simp only [σ₆, Prog.run_ite, Expr.val]
    by_cases hz : σ₅ 12 = 0
    · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte, Prog.run_set]
      exact update_lt hσ₅ (hσ₅ 9) 6 i
    · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte, Prog.run]
      exact hσ₅ i
  have c7 : ((Prog.ite (.reg 12) .skip (.set 6 (.reg 9))).run σ₅).2 ≤ 2 * smallCost S₀ + 2 := by
    rw [Prog.run_ite]
    have := Expr.cost_le_small hS hσ₅ (.reg 9) (by decide) (by decide)
    rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at this
    simp only [Expr.val]
    by_cases hz : σ₅ 12 = 0
    · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte, Prog.run_set]; omega
    · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte, Prog.run]; omega
  have h8' : σ₆ 8 = j := by
    simp only [σ₆, Prog.run_ite, Expr.val]
    by_cases hz : σ₅ 12 = 0
    · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte, Prog.run_set]
      simp [σ₅, σ₄, σ₃, σ₂, σ₁, h8]
    · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte, Prog.run]
      simp [σ₅, σ₄, σ₃, σ₂, σ₁, h8]
  have hj1 : j + 1 < 2 ^ S₀ := by
    have : j < tri (a + l) := by rw [length_runsMasks] at hj; omega
    have := tri_lt_two_pow (a + l)
    omega
  have c8 := Expr.cost_le_small hS hσ₆ (.add (.reg 8) (.lit 1)) (by decide) (by decide)
  rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at c8
  simp only [posBody, Prog.run_seq]
  rw [e1, e2, e3, e4]
  simp only [Prog.run_set]
  rw [show Function.update σ₄ 12 (Expr.val σ₄ stayE) = σ₅ from rfl,
    show ((Prog.ite (.reg 12) .skip (.set 6 (.reg 9))).run σ₅).1 = σ₆ from rfl]
  rw [Prog.set_cost] at c2
  refine ⟨?_, ?_⟩
  · unfold posCost
    omega
  · exact update_lt hσ₆ (by simp only [Expr.val, h8']; exact hj1) 8

end Uniform

end
