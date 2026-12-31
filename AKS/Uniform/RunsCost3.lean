module
/-
  # Cost of the Run Merger's Position Loop

  `posValProg_cost`: following a row's label through `τ` merge layers costs at most
  `posValCost S₀`, polynomial in `S₀`, when every input is below `2^S₀`.
-/
public import AKS.Uniform.RunsCost2

@[expose] public section

namespace Uniform

variable {S₀ a l : ℕ}

/-- The cost bound of `posValProg`: at most `(S₀ + 1)²` passes of `posBody`. -/
def posValCost (S₀ : ℕ) : ℕ :=
  (S₀ + 1) ^ 2 * (posCost S₀ + 1) + 8 * (S₀ + 3) ^ 3 + 8 * smallCost S₀ + 10

theorem tri_le_sq {k S₀ : ℕ} (h : k ≤ S₀) : tri k ≤ (S₀ + 1) ^ 2 := by
  have h1 : tri k ≤ k * (k + 1) := Nat.div_le_self _ _
  have h2 : k * (k + 1) ≤ (S₀ + 1) * (S₀ + 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [sq]; omega

theorem posValProg_cost (hS : 2 ≤ S₀) (hal : a + l + 2 ≤ S₀) {D R N r τ : ℕ} (hD : D ≤ 2 ^ l)
    (hR : R ≤ D * 2 ^ a) (hr : r < R) (hN : N = 2 ^ (a + l)) (hτ : τ ≤ (runsMasks a l).length)
    (hrD : r + 1 + D < 2 ^ S₀) :
    posValProg.cost [D, a, l, N, r, τ] ≤ posValCost S₀ := by
  have hNS : 2 ^ (a + l + 2) ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) hal
  have hp : 2 ^ (a + l + 2) = 4 * 2 ^ (a + l) := by rw [pow_add]; ring
  have haS : 2 ^ a ≤ 2 ^ (a + l) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlen : (runsMasks a l).length ≤ tri (a + l) := by rw [length_runsMasks]; omega
  have hτS : τ ≤ (S₀ + 1) ^ 2 := le_trans hτ (le_trans hlen (tri_le_sq (by omega)))
  have htri := tri_lt_two_pow (a + l)
  unfold Prog.cost posValProg
  simp only [Prog.run_seq]
  set σ := Store.ofList [D, a, l, N, r, τ]
  have hσ : ∀ i, σ i < 2 ^ S₀ := by
    apply ofList_lt
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact lt_two_pow_of_lt (by omega)
    · exact lt_two_pow_of_lt (by omega)
    · rw [hN]; omega
    · omega
    · omega
  have hstart := (mergerPlace_posVal hD hR hr 0 (by omega)).1
  set σ₁ := Function.update σ 7 (2 ^ a)
  set σ₂ := Function.update σ₁ 6 (posStart D a r)
  set σ₃ := Function.update σ₂ 8 0
  have e1 : ((Prog.call pow2Prog [.reg 1] 7).run σ).1 = σ₁ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val]
    rw [show σ 1 = a from rfl, pow2Prog_eval]
  have e2 : ((Prog.set 6 (.add (.mul (.mod (.reg 4) (.reg 0)) (.reg 7)) (.div (.reg 4) (.reg 0)))).run
      σ₁).1 = σ₂ := by
    simp only [Prog.run_set, Expr.val]
    rw [show σ₁ 4 = r from rfl, show σ₁ 0 = D from rfl, show σ₁ 7 = 2 ^ a by simp [σ₁]]
    rfl
  have e3 : ((Prog.set 8 (.lit 0)).run σ₂).1 = σ₃ := rfl
  have hσ₁ : ∀ i, σ₁ i < 2 ^ S₀ := update_lt hσ (by omega) 7
  have hσ₂ : ∀ i, σ₂ i < 2 ^ S₀ := update_lt hσ₁ (by simp only [posVal] at hstart; omega) 6
  have hσ₃ : ∀ i, σ₃ i < 2 ^ S₀ := update_lt hσ₂ (by positivity) 8
  have inv0 : PosInv D a l N r τ 0 σ₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [σ₃, σ₂, σ₁, σ, Store.ofList, posVal]
  have hinv : ∀ j ≤ τ, PosInv D a l N r τ j ((fun σ ↦ (posBody.run σ).1)^[j] σ₃) ∧
      ∀ i, (fun σ ↦ (posBody.run σ).1)^[j] σ₃ i < 2 ^ S₀ := by
    intro j hj
    induction j with
    | zero => exact ⟨inv0, hσ₃⟩
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hu := (mergerPlace_posVal hD hR hr j (by omega)).1
      rw [Function.iterate_succ_apply']
      exact ⟨posBody_step hN (by omega) hu h1,
        (posBody_cost hS hal hN (by omega) hu hrD h1 h2).2⟩
  have hloop := Prog.iter_cost_le_of posBody.run (fun σ ↦ (posBody.run σ).1) (fun _ ↦ rfl)
    (posCost S₀) τ σ₃ fun j hj ↦
      (posBody_cost hS hal hN (by omega) (mergerPlace_posVal hD hR hr j (by omega)).1 hrD
        (hinv j hj.le).1 (hinv j hj.le).2).1
  have c1 : ((Prog.call pow2Prog [.reg 1] 7).run σ).2 ≤ 8 * (S₀ + 3) ^ 3 + smallCost S₀ + 1 := by
    rw [Prog.call_cost]
    have ha := args_cost_le hS hσ [.reg 1] (by decide)
    simp only [List.map_cons, List.map_nil, Expr.val, List.length_cons, List.length_nil] at ha ⊢
    have := pow2Prog_cost_le (S₀ := S₀) (show σ 1 ≤ S₀ by simp [σ, Store.ofList]; omega)
    omega
  have c2 := Expr.cost_le_small hS hσ₁
    (.add (.mul (.mod (.reg 4) (.reg 0)) (.reg 7)) (.div (.reg 4) (.reg 0))) (by decide) (by decide)
  rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at c2
  rw [e1, e2, e3]
  have hreg : ∀ s i, (Expr.reg i).cost s = 1 := fun _ _ ↦ rfl
  have hlit : ∀ s, (Expr.lit 0).cost s = 1 := fun _ ↦ rfl
  simp only [Prog.run_loop, Prog.set_cost, hreg, hlit, Expr.val,
    show σ₃ 5 = τ from rfl]
  have hm : τ * (posCost S₀ + 1) ≤ (S₀ + 1) ^ 2 * (posCost S₀ + 1) := Nat.mul_le_mul_right _ hτS
  unfold posValCost
  omega

/-! **The search for the label** -/

/-- The cost bound of one pass of the search. -/
def bsCost (S₀ : ℕ) : ℕ := stateCost S₀ + 12 * smallCost S₀ + 12

theorem bsStep_snd_le (f : ℕ → Bool) (p : ℕ × ℕ) : (bsStep f p).2 ≤ p.2 := by
  unfold bsStep
  split_ifs <;> simp only [le_refl]
  omega

theorem bsBody_cost (hS : 2 ≤ S₀) (hal : a + l + 2 ≤ S₀) {D R τ s : ℕ}
    (hτ : τ < (runsMasks a l).length) (hRD : R + 1 + D < 2 ^ S₀) {p : ℕ × ℕ} (hp : p.2 ≤ R)
    {σ : Store} (h : BsInv D R a l τ s p σ) (hσ : ∀ i, σ i < 2 ^ S₀) :
    (bsBody.run σ).2 ≤ bsCost S₀ ∧ ∀ i, (bsBody.run σ).1 i < 2 ^ S₀ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have c0 := Expr.cost_le_small hS hσ (.lt (.reg 6) (.reg 7)) (by decide) (by decide)
  have c1 := Expr.cost_le_small hS hσ (.div (.add (.reg 6) (.reg 7)) (.lit 2)) (by decide)
    (by decide)
  rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at c0 c1
  simp only [bsBody, Prog.run_ite, Expr.val, h6, h7]
  by_cases hlt : p.1 < p.2
  · simp only [hlt, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, Prog.run_seq, Prog.run_set,
      Expr.val, h6, h7]
    set m := (p.1 + p.2) / 2
    have hm : m < R := by omega
    set σ₁ := Function.update σ 8 m
    have q : ∀ i, i ≠ 8 → σ₁ i = σ i := fun i hi ↦ by simp [σ₁, hi]
    have hσ₁ : ∀ i, σ₁ i < 2 ^ S₀ := update_lt hσ (by omega) 8
    set b := stateBit D m a l τ s
    set σ₂ := Function.update σ₁ 9 b.toNat
    have hb : b.toNat ≤ 1 := by cases b <;> simp
    have hσ₂ : ∀ i, σ₂ i < 2 ^ S₀ := update_lt hσ₁ (by omega) 9
    have e2 : ((Prog.call stateBitProg [.reg 0, .reg 8, .reg 2, .reg 3, .reg 4, .reg 5] 9).run
        σ₁).1 = σ₂ := by
      rw [Prog.run_call']
      simp only [List.map_cons, List.map_nil, Expr.val, q 0 (by omega), q 2 (by omega),
        q 3 (by omega), q 4 (by omega), q 5 (by omega), h0, h2, h3, h4, h5,
        show σ₁ 8 = m by simp [σ₁], stateBitProg_eval _ hτ]
      rfl
    have c2 : ((Prog.call stateBitProg [.reg 0, .reg 8, .reg 2, .reg 3, .reg 4, .reg 5] 9).run
        σ₁).2 ≤ stateCost S₀ + 6 * smallCost S₀ + 1 := by
      rw [Prog.call_cost]
      have ha := args_cost_le hS hσ₁ [.reg 0, .reg 8, .reg 2, .reg 3, .reg 4, .reg 5] (by decide)
      simp only [List.map_cons, List.map_nil, Expr.val, List.length_cons, List.length_nil,
        q 0 (by omega), q 2 (by omega), q 3 (by omega), q 4 (by omega), q 5 (by omega),
        h0, h2, h3, h4, h5, show σ₁ 8 = m by simp [σ₁]] at ha ⊢
      have hin : ∀ x ∈ [D, m, a, l, τ, s], x < 2 ^ S₀ := by
        intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact h2 ▸ hσ 2
        · exact h3 ▸ hσ 3
        · exact h4 ▸ hσ 4
        · exact h5 ▸ hσ 5
      have := stateBitProg_cost hS hin hal hτ (by omega)
      omega
    have c3 := Expr.cost_le_small hS hσ₂ (.add (.reg 8) (.lit 1)) (by decide) (by decide)
    rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at c3
    have h98 : σ₂ 8 = m := by simp [σ₂, σ₁]
    rw [e2]
    simp only [Prog.run_ite, Expr.val, show σ₂ 9 = b.toNat by simp [σ₂]]
    by_cases hb' : b = true
    · simp only [hb', Bool.toNat_true, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
        Prog.run_set, Expr.val, h98]
      refine ⟨?_, update_lt hσ₂ (by omega) 6⟩
      have : (Expr.reg 9).cost σ₂ = 1 := rfl
      unfold bsCost; omega
    · have hb'' : b = false := by simpa using hb'
      simp only [hb'', Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, Prog.run_set,
        Expr.val, h98]
      refine ⟨?_, update_lt hσ₂ (by omega) 7⟩
      have : (Expr.reg 9).cost σ₂ = 1 := rfl
      have : (Expr.reg 8).cost σ₂ = 1 := rfl
      unfold bsCost; omega
  · simp only [hlt, ↓reduceIte, ne_eq, not_true_eq_false, Prog.run]
    exact ⟨by unfold bsCost; omega, hσ⟩

end Uniform

end
