module
/-
  # Modular Powers

  `powModProg`: `b^e % m` for inputs `b, e, m`, by square-and-multiply over the `size e` bits of
  `e`. `powModProg_eval` gives its value; `powModProg_cost` bounds its cost by `powCost S₀`,
  cubic in `S₀`, when every input is below `2^S₀`.
-/
public import AKS.Uniform.ExprBound
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Uniform

/-- One pass: multiply in the base if the low bit of the exponent is set, square the base,
    halve the exponent. Registers: `2 = m`, `3` the result, `4` the base, `5` the exponent. -/
def powBody : Prog :=
  .seq (.ite (.mod (.reg 5) (.lit 2)) (.set 3 (.mod (.mul (.reg 3) (.reg 4)) (.reg 2))) .skip)
    (.seq (.set 4 (.mod (.mul (.reg 4) (.reg 4)) (.reg 2))) (.set 5 (.div (.reg 5) (.lit 2))))

/-- `b^e % m` for inputs `b, e, m`. -/
def powModProg : Prog :=
  .seq (.set 3 (.mod (.lit 1) (.reg 2)))
  (.seq (.set 4 (.mod (.reg 0) (.reg 2)))
  (.seq (.set 5 (.reg 1))
  (.seq (.loop (.size (.reg 1)) powBody)
  (.set 0 (.reg 3)))))

/-- A pass as a store map. -/
def powStep (σ : Store) : Store := (powBody.run σ).1

theorem powStep_3 (σ : Store) :
    powStep σ 3 = if σ 5 % 2 = 0 then σ 3 else σ 3 * σ 4 % σ 2 := by
  by_cases h : σ 5 % 2 = 0 <;> simp [powStep, powBody, Expr.val, Prog.run, h]

theorem powStep_4 (σ : Store) : powStep σ 4 = σ 4 * σ 4 % σ 2 := by
  by_cases h : σ 5 % 2 = 0 <;> simp [powStep, powBody, Expr.val, Prog.run, h]

theorem powStep_5 (σ : Store) : powStep σ 5 = σ 5 / 2 := by
  by_cases h : σ 5 % 2 = 0 <;> simp [powStep, powBody, Expr.val, Prog.run, h]

theorem powStep_ne (σ : Store) {i : ℕ} (h3 : i ≠ 3) (h4 : i ≠ 4) (h5 : i ≠ 5) :
    powStep σ i = σ i := by
  by_cases h : σ 5 % 2 = 0 <;> simp [powStep, powBody, Expr.val, Prog.run, h, h3, h4, h5]

/-- What a pass keeps: the inputs, the exponent `e / 2^j`, and `r · x^k = b^e` mod `m`. -/
def PowInv (b e m j : ℕ) (σ : Store) : Prop :=
  σ 0 = b ∧ σ 1 = e ∧ σ 2 = m ∧ σ 5 = e / 2 ^ j ∧ σ 3 < m ∧ σ 4 < m ∧
    (σ 3 : ZMod m) * (σ 4 : ZMod m) ^ σ 5 = (b : ZMod m) ^ e

theorem powStep_inv {b e m j : ℕ} (hm : 0 < m) {σ : Store} (h : PowInv b e m j σ) :
    PowInv b e m (j + 1) (powStep σ) := by
  obtain ⟨h0, h1, h2, h5, h3, h4, hz⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, Nat.lt_of_lt_of_le (by rw [powStep_4, h2]; exact Nat.mod_lt _ hm)
    le_rfl, ?_⟩
  · rw [powStep_ne σ (by omega) (by omega) (by omega), h0]
  · rw [powStep_ne σ (by omega) (by omega) (by omega), h1]
  · rw [powStep_ne σ (by omega) (by omega) (by omega), h2]
  · rw [powStep_5, h5, Nat.div_div_eq_div_mul, pow_succ]
  · rw [powStep_3, h2]
    split
    · exact h3
    · exact Nat.mod_lt _ hm
  · rw [powStep_3, powStep_4, powStep_5, h2, ← hz]
    set k := σ 5
    have hk := Nat.mod_add_div k 2
    have e4 : ((σ 4 * σ 4 % m : ℕ) : ZMod m) = (σ 4 : ZMod m) ^ 2 := by
      rw [ZMod.natCast_mod, Nat.cast_mul, sq]
    rw [e4, ← pow_mul]
    split
    · rename_i hb
      conv_rhs => rw [← hk, hb, zero_add]
    · rename_i hb
      have hb1 : k % 2 = 1 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul]
      conv_rhs => rw [← hk, hb1, pow_add, pow_one]
      ring

theorem powModProg_eval {b e m : ℕ} (hm : 0 < m) : powModProg.eval [b, e, m] = b ^ e % m := by
  set σ := Store.ofList [b, e, m]
  set σ₃ := Function.update (Function.update (Function.update σ 3 (1 % m)) 4 (b % m)) 5 e
  have inv0 : PowInv b e m 0 σ₃ := by
    refine ⟨by simp [σ₃, σ, Store.ofList], by simp [σ₃, σ, Store.ofList],
      by simp [σ₃, σ, Store.ofList], by simp [σ₃], by simp [σ₃]; exact Nat.mod_lt _ hm,
      by simp [σ₃]; exact Nat.mod_lt _ hm, ?_⟩
    rw [show σ₃ 3 = 1 % m by simp [σ₃], show σ₃ 4 = b % m by simp [σ₃], show σ₃ 5 = e by simp [σ₃]]
    simp only [ZMod.natCast_mod, Nat.cast_one, one_mul]
  have hinv : ∀ j, PowInv b e m j (powStep^[j] σ₃) := by
    intro j
    induction j with
    | zero => exact inv0
    | succ j ih => rw [Function.iterate_succ_apply']; exact powStep_inv hm ih
  have e3 : ((Prog.set 3 (.mod (.lit 1) (.reg 2))).run σ).1 = Function.update σ 3 (1 % m) := rfl
  simp only [Prog.eval, powModProg, Prog.run_seq, Prog.run_set, Prog.run_loop]
  rw [show Expr.val (Function.update (Function.update (Function.update σ 3
      (Expr.val σ (.mod (.lit 1) (.reg 2)))) 4 (Expr.val (Function.update σ 3
      (Expr.val σ (.mod (.lit 1) (.reg 2)))) (.mod (.reg 0) (.reg 2)))) 5
      (Expr.val (Function.update (Function.update σ 3 (Expr.val σ (.mod (.lit 1) (.reg 2)))) 4
      (Expr.val (Function.update σ 3 (Expr.val σ (.mod (.lit 1) (.reg 2)))) (.mod (.reg 0)
      (.reg 2)))) (.reg 1))) (.size (.reg 1)) = e.size from rfl]
  rw [show Function.update (Function.update (Function.update σ 3
      (Expr.val σ (.mod (.lit 1) (.reg 2)))) 4 (Expr.val (Function.update σ 3
      (Expr.val σ (.mod (.lit 1) (.reg 2)))) (.mod (.reg 0) (.reg 2)))) 5
      (Expr.val (Function.update (Function.update σ 3 (Expr.val σ (.mod (.lit 1) (.reg 2)))) 4
      (Expr.val (Function.update σ 3 (Expr.val σ (.mod (.lit 1) (.reg 2)))) (.mod (.reg 0)
      (.reg 2)))) (.reg 1)) = σ₃ from rfl]
  rw [Prog.iter_fst _ powStep (fun _ ↦ rfl)]
  simp only [Expr.val, Function.update_self]
  obtain ⟨-, -, -, h5, h3, -, hz⟩ := hinv e.size
  rw [h5, Nat.div_eq_of_lt (Nat.lt_size_self e), pow_zero, mul_one, ← Nat.cast_pow,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h3] at hz
  exact hz

/-! **Cost** -/

theorem powStep_lt {S₀ : ℕ} {σ : Store} (hσ : ∀ i, σ i < 2 ^ S₀) (h2 : 0 < σ 2) :
    ∀ i, powStep σ i < 2 ^ S₀ := by
  have hm : ∀ x, x % σ 2 < 2 ^ S₀ := fun x ↦ lt_trans (Nat.mod_lt _ h2) (hσ 2)
  intro i
  by_cases i3 : i = 3
  · subst i3; rw [powStep_3]; split
    · exact hσ 3
    · exact hm _
  by_cases i4 : i = 4
  · subst i4; rw [powStep_4]; exact hm _
  by_cases i5 : i = 5
  · subst i5; rw [powStep_5]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (hσ 5)
  rw [powStep_ne σ i3 i4 i5]; exact hσ i

theorem powBody_cost {S₀ : ℕ} (hS : 2 ≤ S₀) {σ : Store} (hσ : ∀ i, σ i < 2 ^ S₀) (h2 : 0 < σ 2) :
    (powBody.run σ).2 ≤ 4 * smallCost S₀ + 4 := by
  have hm : ∀ x, x % σ 2 < 2 ^ S₀ := fun x ↦ lt_trans (Nat.mod_lt _ h2) (hσ 2)
  set σ₁ := ((Prog.ite (.mod (.reg 5) (.lit 2)) (.set 3 (.mod (.mul (.reg 3) (.reg 4)) (.reg 2)))
    .skip).run σ).1
  have k0 := Expr.cost_le_small hS hσ (.mod (.reg 5) (.lit 2)) (by decide) (by decide)
  have k1 := Expr.cost_le_small hS hσ (.mod (.mul (.reg 3) (.reg 4)) (.reg 2)) (by decide)
    (by decide)
  have h1 : (∀ i, σ₁ i < 2 ^ S₀) ∧ σ₁ 2 = σ 2 ∧
      ((Prog.ite (.mod (.reg 5) (.lit 2)) (.set 3 (.mod (.mul (.reg 3) (.reg 4)) (.reg 2)))
        .skip).run σ).2 ≤ 2 * smallCost S₀ + 2 := by
    rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at k0 k1
    have k : 1 ≤ smallCost S₀ := Nat.one_le_iff_ne_zero.mpr (by unfold smallCost; positivity)
    by_cases h : σ 5 % 2 = 0
    · have e : ((Prog.ite (.mod (.reg 5) (.lit 2)) (.set 3 (.mod (.mul (.reg 3) (.reg 4)) (.reg 2)))
          .skip).run σ) = (σ, 1 + Expr.cost σ (.mod (.reg 5) (.lit 2)) + 1) := by
        simp [Expr.val, h, Prog.run]
      simp only [σ₁, e]
      exact ⟨hσ, by simp, by omega⟩
    · have e : ((Prog.ite (.mod (.reg 5) (.lit 2)) (.set 3 (.mod (.mul (.reg 3) (.reg 4)) (.reg 2)))
          .skip).run σ) = (Function.update σ 3 (σ 3 * σ 4 % σ 2),
            Expr.cost σ (.mod (.mul (.reg 3) (.reg 4)) (.reg 2)) + 1 +
              Expr.cost σ (.mod (.reg 5) (.lit 2)) + 1) := by
        simp [Prog.run_ite, Expr.val, h]
      simp only [σ₁, e]
      exact ⟨update_lt hσ (hm _) 3, by simp, by omega⟩
  obtain ⟨hσ₁, h12, c1⟩ := h1
  have hσ₂ : ∀ i, Function.update σ₁ 4 (σ₁ 4 * σ₁ 4 % σ₁ 2) i < 2 ^ S₀ :=
    update_lt hσ₁ (by rw [h12]; exact hm _) 4
  have k2 := Expr.cost_le_small hS hσ₁ (.mod (.mul (.reg 4) (.reg 4)) (.reg 2)) (by decide)
    (by decide)
  have k3 := Expr.cost_le_small hS hσ₂ (.div (.reg 5) (.lit 2)) (by decide) (by decide)
  rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at k2 k3
  simp only [powBody, Prog.run_seq, Prog.set_cost]
  have e2 : ((Prog.set 4 (.mod (.mul (.reg 4) (.reg 4)) (.reg 2))).run σ₁).1 =
      Function.update σ₁ 4 (σ₁ 4 * σ₁ 4 % σ₁ 2) := rfl
  rw [show ((Prog.ite (.mod (.reg 5) (.lit 2)) (.set 3 (.mod (.mul (.reg 3) (.reg 4)) (.reg 2)))
    .skip).run σ).1 = σ₁ from rfl, e2]
  omega

/-- The cost bound of `powModProg`. -/
def powCost (S₀ : ℕ) : ℕ := S₀ * (4 * smallCost S₀ + 5) + 5 * smallCost S₀ + 10

theorem powModProg_cost {S₀ b e m : ℕ} (hS : 2 ≤ S₀) (hm : 0 < m) (hb : b < 2 ^ S₀)
    (he : e < 2 ^ S₀) (hm' : m < 2 ^ S₀) : powModProg.cost [b, e, m] ≤ powCost S₀ := by
  unfold Prog.cost powModProg
  simp only [Prog.run_seq]
  set σ := Store.ofList [b, e, m]
  have hσ : ∀ i, σ i < 2 ^ S₀ := ofList_lt (by simp; omega)
  set σ₁ := Function.update σ 3 (1 % m)
  set σ₂ := Function.update σ₁ 4 (b % m)
  set σ₃ := Function.update σ₂ 5 e
  have e1 : ((Prog.set 3 (.mod (.lit 1) (.reg 2))).run σ).1 = σ₁ := rfl
  have e2 : ((Prog.set 4 (.mod (.reg 0) (.reg 2))).run σ₁).1 = σ₂ := rfl
  have e3 : ((Prog.set 5 (.reg 1)).run σ₂).1 = σ₃ := rfl
  have hσ₁ : ∀ i, σ₁ i < 2 ^ S₀ := update_lt hσ (lt_trans (Nat.mod_lt _ hm) hm') 3
  have hσ₂ : ∀ i, σ₂ i < 2 ^ S₀ := update_lt hσ₁ (lt_trans (Nat.mod_lt _ hm) hm') 4
  have hσ₃ : ∀ i, σ₃ i < 2 ^ S₀ := update_lt hσ₂ he 5
  have hj : ∀ j, (∀ i, (powStep^[j] σ₃) i < 2 ^ S₀) ∧ (powStep^[j] σ₃) 2 = m := by
    intro j
    induction j with
    | zero => exact ⟨hσ₃, by simp [σ₃, σ₂, σ₁, σ, Store.ofList]⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨powStep_lt ih.1 (by rw [ih.2]; exact hm), ?_⟩
      rw [powStep_ne _ (by omega) (by omega) (by omega), ih.2]
  have hloop := Prog.iter_cost_le_of powBody.run powStep (fun _ ↦ rfl) (4 * smallCost S₀ + 4)
    e.size σ₃ fun j _ ↦ powBody_cost hS (hj j).1 (by rw [(hj j).2]; exact hm)
  have k1 := Expr.cost_le_small hS hσ (.mod (.lit 1) (.reg 2)) (by decide) (by decide)
  have k2 := Expr.cost_le_small hS hσ₁ (.mod (.reg 0) (.reg 2)) (by decide) (by decide)
  have k4 := Expr.cost_le_small hS hσ₃ (.size (.reg 1)) (by decide) (by decide)
  rw [← show smallCost S₀ = 10 ^ 6 * (S₀ + 1) ^ 2 from rfl] at k1 k2 k4
  have hsz : e.size ≤ S₀ := Nat.size_le.mpr he
  have hm2 : e.size * (4 * smallCost S₀ + 4 + 1) ≤ S₀ * (4 * smallCost S₀ + 5) :=
    Nat.mul_le_mul hsz le_rfl
  rw [e1, e2, e3]
  simp only [Prog.run_loop, Prog.set_cost, show Expr.val σ₃ (.size (.reg 1)) = e.size from rfl]
  have r1 : (Expr.reg 1).cost σ₂ = 1 := rfl
  have r3 : ∀ s, (Expr.reg 3).cost s = 1 := fun _ ↦ rfl
  simp only [r3]
  unfold powCost
  omega

end Uniform

end
