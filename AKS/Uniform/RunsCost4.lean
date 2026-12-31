module
/-
  # Cost of the Run Merger's Partner Program

  `labelProg_cost`: the binary search for the label at a slot, and
  `mergerPartnerProg_cost`: the whole partner program, both polynomial in `S₀` when every
  input is below `2^S₀`.
-/
public import AKS.Uniform.RunsCost3

@[expose] public section

namespace Uniform

variable {S₀ a l : ℕ}

/-- The cost bound of `labelProg`: at most `S₀` search passes. -/
def labelCost (S₀ : ℕ) : ℕ := S₀ * (bsCost S₀ + 1) + 6 * smallCost S₀ + 10

theorem labelProg_cost (hS : 2 ≤ S₀) (hal : a + l + 2 ≤ S₀) {D R τ s : ℕ}
    (hτ : τ < (runsMasks a l).length) (hRD : R + 1 + D < 2 ^ S₀)
    (hin : ∀ x ∈ [D, R, a, l, τ, s], x < 2 ^ S₀) :
    labelProg.cost [D, R, a, l, τ, s] ≤ labelCost S₀ := by
  unfold Prog.cost labelProg
  simp only [Prog.run_seq]
  set σ := Store.ofList [D, R, a, l, τ, s]
  have hσ : ∀ i, σ i < 2 ^ S₀ := ofList_lt hin
  set σ₁ := Function.update σ 6 0
  set σ₂ := Function.update σ₁ 7 R
  have e1 : ((Prog.set 6 (.lit 0)).run σ).1 = σ₁ := rfl
  have e2 : ((Prog.set 7 (.reg 1)).run σ₁).1 = σ₂ := rfl
  have hσ₁ : ∀ i, σ₁ i < 2 ^ S₀ := update_lt hσ (by positivity) 6
  have hσ₂ : ∀ i, σ₂ i < 2 ^ S₀ := update_lt hσ₁ (by omega) 7
  have inv0 : BsInv D R a l τ s (0, R) σ₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [σ₂, σ₁, σ, Store.ofList]
  have hinv : ∀ j, BsInv D R a l τ s ((bsStep fun t ↦ stateBit D t a l τ s)^[j] (0, R))
      ((fun σ ↦ (bsBody.run σ).1)^[j] σ₂) ∧
      ((bsStep fun t ↦ stateBit D t a l τ s)^[j] (0, R)).2 ≤ R ∧
      ∀ i, (fun σ ↦ (bsBody.run σ).1)^[j] σ₂ i < 2 ^ S₀ := by
    intro j
    induction j with
    | zero => exact ⟨inv0, le_rfl, hσ₂⟩
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨bsBody_step hτ h1, (bsStep_snd_le _ _).trans h2,
        (bsBody_cost hS hal hτ hRD h2 h1 h3).2⟩
  have hloop := Prog.iter_cost_le_of bsBody.run (fun σ ↦ (bsBody.run σ).1) (fun _ ↦ rfl)
    (bsCost S₀) R.size σ₂ fun j _ ↦
      (bsBody_cost hS hal hτ hRD (hinv j).2.1 (hinv j).1 (hinv j).2.2).1
  have hsize : R.size ≤ S₀ := Nat.size_le.mpr (by omega)
  have cfin : ∀ σ' : Store, (∀ i, σ' i < 2 ^ S₀) →
      ((Prog.ite (.lt (.reg 6) (.reg 1)) (.set 0 (.add (.reg 6) (.lit 1))) (.set 0 (.lit 0))).run
        σ').2 ≤ 2 * smallCost S₀ + 2 := by
    intro σ' hσ'
    have k1 := Expr.cost_le_small hS hσ' (.lt (.reg 6) (.reg 1)) (by decide) (by decide)
    have k2 := Expr.cost_le_small hS hσ' (.add (.reg 6) (.lit 1)) (by decide) (by decide)
    have k3 : (Expr.lit 0).cost σ' = 1 := rfl
    rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at k1 k2
    have k0 : 1 ≤ smallCost S₀ := Nat.one_le_iff_ne_zero.mpr (by unfold smallCost; positivity)
    rw [Prog.run_ite]
    by_cases hc : (Expr.lt (.reg 6) (.reg 1)).val σ' = 0
    · simp only [ne_eq, hc, not_true_eq_false, ↓reduceIte, Prog.run_set]; omega
    · simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte, Prog.run_set]; omega
  have k4 := Expr.cost_le_small hS hσ₂ (.size (.reg 1)) (by decide) (by decide)
  rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at k4
  have hend := cfin (Prog.iter bsBody.run R.size σ₂).1 (by
    rw [Prog.iter_fst _ (fun σ ↦ (bsBody.run σ).1) (fun _ ↦ rfl)]
    exact (hinv R.size).2.2)
  rw [e1, e2]
  simp only [Prog.run_loop, Prog.set_cost, show Expr.val σ₂ (.size (.reg 1)) = R.size from rfl]
  have hreg : (Expr.reg 1).cost σ₁ = 1 := rfl
  have hlit : (Expr.lit 0).cost σ = 1 := rfl
  have hm : R.size * (bsCost S₀ + 1) ≤ S₀ * (bsCost S₀ + 1) := Nat.mul_le_mul_right _ hsize
  unfold labelCost
  omega

/-! **The partner** -/

/-- The cost bound of `mergerPartnerProg`. -/
def mergerCost (S₀ : ℕ) : ℕ :=
  posValCost S₀ + bitonicCost S₀ + labelCost S₀ + 30 * smallCost S₀ + 30

theorem mergerPartnerProg_cost (hS : 2 ≤ S₀) (hal : a + l + 2 ≤ S₀) {D R N w τ : ℕ}
    (hD : D ≤ 2 ^ l) (hR : R ≤ D * 2 ^ a) (hw : w < R) (hN : N = 2 ^ (a + l))
    (hRD : R + 1 + D < 2 ^ S₀) (hτS : τ < 2 ^ S₀) :
    mergerPartnerProg.cost [D, R, a, l, N, w, τ] ≤ mergerCost S₀ := by
  have hNS : 2 ^ (a + l + 2) ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) hal
  have hp : 2 ^ (a + l + 2) = 4 * 2 ^ (a + l) := by rw [pow_add]; ring
  have htri := tri_lt_two_pow (a + l)
  have k0 : 1 ≤ smallCost S₀ := Nat.one_le_iff_ne_zero.mpr (by unfold smallCost; positivity)
  unfold Prog.cost mergerPartnerProg
  set σ := Store.ofList [D, R, a, l, N, w, τ]
  have hσ : ∀ i, σ i < 2 ^ S₀ := by
    apply ofList_lt
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact lt_two_pow_of_lt (by omega)
    · exact lt_two_pow_of_lt (by omega)
    · rw [hN]; omega
    · omega
    · exact hτS
  have kc := Expr.cost_le_small hS hσ
    (.lt (.reg 6) (.sub (triE (.add (.reg 2) (.reg 3))) (triE (.reg 2)))) (by decide) (by decide)
  rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at kc
  have hcv : (Expr.lt (.reg 6) (.sub (triE (.add (.reg 2) (.reg 3))) (triE (.reg 2)))).val σ =
      (decide (τ < tri (a + l) - tri a)).toNat := by
    simp only [Expr.val, triE_val, show σ 6 = τ from rfl, show σ 2 = a from rfl,
      show σ 3 = l from rfl]
    by_cases h : τ < tri (a + l) - tri a <;> simp [h]
  rw [Prog.run_ite, hcv]
  by_cases hτ : τ < tri (a + l) - tri a
  · have hτ' : τ < (runsMasks a l).length := by rw [length_runsMasks]; exact hτ
    simp only [hτ, decide_true, Bool.toNat_true, ne_eq, one_ne_zero, not_false_eq_true,
      ↓reduceIte, Prog.run_seq]
    set u := posVal D a l w τ
    have hu : u < 2 ^ (a + l) := (mergerPlace_posVal hD hR hw τ hτ'.le).1
    set v := u ^^^ mergeMask a l τ
    have hv : v < 2 ^ (a + l) := Nat.xor_lt_two_pow hu (mergeMask_lt hτ')
    have hb : bitonicPartnerVal (a + l) u (tri a + τ) = v + 1 := bitonicPartnerVal_runs hτ' ⟨u, hu⟩
    set σ₁ := Function.update σ 7 u
    set σ₂ := Function.update σ₁ 8 (bitonicPartnerVal (a + l) u (tri a + τ))
    have hσ₁ : ∀ i, σ₁ i < 2 ^ S₀ := update_lt hσ (by omega) 7
    have hσ₂ : ∀ i, σ₂ i < 2 ^ S₀ := update_lt hσ₁ (by rw [hb]; omega) 8
    have e1 : ((Prog.call posValProg [.reg 0, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6] 7).run σ).1
        = σ₁ := by
      rw [Prog.run_call']
      simp only [List.map_cons, List.map_nil, Expr.val]
      rw [show σ 0 = D from rfl, show σ 2 = a from rfl, show σ 3 = l from rfl,
        show σ 4 = N from rfl, show σ 5 = w from rfl, show σ 6 = τ from rfl,
        posValProg_eval hD hR hw hN hτ'.le]
    have e2 : ((Prog.call bitonicPartnerProg [.reg 4, .reg 7, .add (triE (.reg 2)) (.reg 6)] 8).run
        σ₁).1 = σ₂ := by
      rw [Prog.run_call']
      simp only [List.map_cons, List.map_nil, Expr.val, triE_val]
      rw [show σ₁ 4 = N from rfl, show σ₁ 7 = u by simp [σ₁], show σ₁ 2 = a from rfl,
        show σ₁ 6 = τ from rfl, bitonicPartnerProg_eval, hN, size_two_pow_sub_one]
    have c1 : ((Prog.call posValProg [.reg 0, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6] 7).run σ).2
        ≤ posValCost S₀ + 6 * smallCost S₀ + 1 := by
      rw [Prog.call_cost]
      have ha := args_cost_le hS hσ [.reg 0, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6] (by decide)
      simp only [List.map_cons, List.map_nil, Expr.val, List.length_cons, List.length_nil] at ha ⊢
      rw [show σ 0 = D from rfl, show σ 2 = a from rfl, show σ 3 = l from rfl,
        show σ 4 = N from rfl, show σ 5 = w from rfl, show σ 6 = τ from rfl]
      have := posValProg_cost hS hal hD hR hw hN hτ'.le (by omega)
      omega
    have c2 : ((Prog.call bitonicPartnerProg [.reg 4, .reg 7, .add (triE (.reg 2)) (.reg 6)] 8).run
        σ₁).2 ≤ bitonicCost S₀ + 3 * smallCost S₀ + 1 := by
      rw [Prog.call_cost]
      have ha := args_cost_le hS hσ₁ [.reg 4, .reg 7, .add (triE (.reg 2)) (.reg 6)] (by decide)
      simp only [List.map_cons, List.map_nil, Expr.val, triE_val, List.length_cons,
        List.length_nil] at ha ⊢
      rw [show σ₁ 4 = N from rfl, show σ₁ 7 = u by simp [σ₁], show σ₁ 2 = a from rfl,
        show σ₁ 6 = τ from rfl]
      have ha' : _ ≤ 3 * smallCost S₀ := ha.trans (le_of_eq (by norm_num))
      exact Nat.add_le_add_right
        (Nat.add_le_add (bitonicPartnerProg_cost_le hal hN hu (by omega)) ha') 1
    have c3 : ((Prog.call labelProg [.reg 0, .reg 1, .reg 2, .reg 3, .reg 6, .sub (.reg 8) (.lit 1)]
        0).run σ₂).2 ≤ labelCost S₀ + 6 * smallCost S₀ + 1 := by
      rw [Prog.call_cost]
      have ha := args_cost_le hS hσ₂ [.reg 0, .reg 1, .reg 2, .reg 3, .reg 6, .sub (.reg 8) (.lit 1)]
        (by decide)
      simp only [List.map_cons, List.map_nil, Expr.val, List.length_cons, List.length_nil] at ha ⊢
      rw [show σ₂ 0 = D from rfl, show σ₂ 1 = R from rfl, show σ₂ 2 = a from rfl,
        show σ₂ 3 = l from rfl, show σ₂ 6 = τ from rfl, show σ₂ 8 = v + 1 by simp [σ₂, hb],
        Nat.add_sub_cancel]
      have hin : ∀ x ∈ [D, R, a, l, τ, v], x < 2 ^ S₀ := by
        intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact lt_two_pow_of_lt (by omega)
        · exact lt_two_pow_of_lt (by omega)
        · exact hτS
        · omega
      have ha' : _ ≤ 6 * smallCost S₀ := ha.trans (le_of_eq (by norm_num))
      exact Nat.add_le_add_right (Nat.add_le_add (labelProg_cost hS hal hτ' hRD hin) ha') 1
    rw [e1, e2]
    unfold mergerCost
    omega
  · simp only [hτ, decide_false, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte,
      Prog.run_set]
    have : (Expr.lit 0).cost σ = 1 := rfl
    unfold mergerCost
    omega

/-- The depth program costs at most a small constant times `(S₀ + 1)²`. -/
theorem mergerDepthProg_cost (hS : 2 ≤ S₀) {D R N : ℕ} (hin : ∀ x ∈ [D, R, a, l, N], x < 2 ^ S₀) :
    mergerDepthProg.cost [D, R, a, l, N] ≤ smallCost S₀ + 1 := by
  unfold Prog.cost mergerDepthProg
  rw [Prog.set_cost]
  have := Expr.cost_le_small hS (ofList_lt hin)
    (.sub (triE (.add (.reg 2) (.reg 3))) (triE (.reg 2))) (by decide) (by decide)
  unfold smallCost
  omega

end Uniform

end
