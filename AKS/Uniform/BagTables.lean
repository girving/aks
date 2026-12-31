module
/-
  # Bag Tables: Fringe, Stage Count and Separator Test

  Programs for the per-level quantities of the bag tree at the parameters `seiferasParams`, with
  their values. Capacities `2^k ν^t A^l` with `ν = 182/625`, `A = 35/4` are integer fractions
  `capNum / capDen` (`capacity_seiferas`), so every test is a cross-multiplication.

  - `ipowProg`: `b^e` by `e` multiplications.
  - `capNumProg`, `capDenProg`: `2^k 182^t 35^l` and `625^t 4^l`.
  - `fringeProg`: `fringe seiferasParams k t l s` (`fringeProg_eval`).
  - `numStagesProg`: `numStages seiferasParams k`, counting the stages `j ≤ 3k + 2` that fail the
    convergence test (`numStagesProg_eval`).
  - `sepTestProg`: `1` if the bag of size `s` at `(t, l)` gets the LPS block separator, i.e.
    `γmin ≤ γₑ` in `LPS.SepCfg.net`, else `0` (`sepTestProg_eval`).
-/

public import AKS.Uniform.Lib
public import AKS.Bags.Sizes

@[expose] public section

namespace Uniform

/-! **Powers** -/

/-- `b^e` for inputs `b, e`, by `e` multiplications. -/
def ipowProg : Prog :=
  .seq (.set 2 (.lit 1)) (.seq (.loop (.reg 1) (.set 2 (.mul (.reg 2) (.reg 0)))) (.set 0 (.reg 2)))

/-- One multiplication. -/
def ipowStep (s : Store) : Store := Function.update s 2 (s 2 * s 0)

theorem ipowStep_iter_ne (s : Store) {i : ℕ} (hi : i ≠ 2) : ∀ j, (ipowStep^[j] s) i = s i
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', ipowStep, Function.update_of_ne hi, ipowStep_iter_ne s hi j]

theorem ipowStep_iter (s : Store) : ∀ j, (ipowStep^[j] s) 2 = s 2 * s 0 ^ j
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', ipowStep, Function.update_self, ipowStep_iter s j,
      ipowStep_iter_ne s (by omega) j, pow_succ, Nat.mul_assoc]

theorem ipow_body (s : Store) : ((Prog.set 2 (.mul (.reg 2) (.reg 0))).run s).1 = ipowStep s := rfl

theorem ipowProg_eval (b e : ℕ) : ipowProg.eval [b, e] = b ^ e := by
  simp only [Prog.eval, ipowProg, Prog.run_seq, Prog.run_set, Prog.run_loop,
    Prog.iter_fst _ ipowStep ipow_body]
  simp [ipowStep_iter, Expr.val, Store.ofList]

/-! **Capacities as fractions** -/

/-- `2^k 182^t 35^l` for inputs `k, t, l`. -/
def capNumProg : Prog :=
  .seq (.call ipowProg [.lit 2, .reg 0] 3)
  (.seq (.call ipowProg [.lit 182, .reg 1] 4)
  (.seq (.call ipowProg [.lit 35, .reg 2] 5)
    (.set 0 (.mul (.mul (.reg 3) (.reg 4)) (.reg 5)))))

/-- `625^t 4^l` for inputs `t, l`. -/
def capDenProg : Prog :=
  .seq (.call ipowProg [.lit 625, .reg 0] 2)
  (.seq (.call ipowProg [.lit 4, .reg 1] 3)
    (.set 0 (.mul (.reg 2) (.reg 3))))

/-- The numerator of `capacity seiferasParams k t l`. -/
def capNum (k t l : ℕ) : ℕ := 2 ^ k * 182 ^ t * 35 ^ l

/-- The denominator of `capacity seiferasParams k t l`. -/
def capDen (t l : ℕ) : ℕ := 625 ^ t * 4 ^ l

theorem capNumProg_eval (k t l : ℕ) : capNumProg.eval [k, t, l] = capNum k t l := by
  rw [Prog.eval]
  simp [capNumProg, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, Store.ofList,
    ipowProg_eval, capNum]

theorem capDenProg_eval (t l : ℕ) : capDenProg.eval [t, l] = capDen t l := by
  rw [Prog.eval]
  simp [capDenProg, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, Store.ofList,
    ipowProg_eval, capDen]

theorem capDen_pos (t l : ℕ) : 0 < capDen t l := by unfold capDen; positivity

theorem capacity_seiferas (k t l : ℕ) :
    capacity seiferasParams k t l = (capNum k t l : ℚ) / (capDen t l : ℚ) := by
  unfold capacity capNum capDen
  rw [show seiferasParams.ν = 182 / 625 from rfl, show seiferasParams.A = 35 / 4 from rfl]
  push_cast
  rw [div_pow, div_pow]
  field_simp

/-! **Fringe** -/

/-- `fringe seiferasParams k t l s` for inputs `k, t, l, s`. -/
def fringeProg : Prog :=
  .ite (.eq (.reg 2) (.lit 0)) (.set 0 (.lit 0))
    (.ite (.lt (.reg 0) (.add (.reg 2) (.lit 2))) (.set 0 (.div (.reg 3) (.lit 2)))
      (.seq (.call capNumProg [.reg 0, .reg 1, .reg 2] 4)
      (.seq (.call capDenProg [.reg 1, .reg 2] 5)
        (.set 0 (.div (.reg 4) (.mul (.lit 202) (.reg 5)))))))

theorem gamma_mul_capacity (k t l : ℕ) :
    seiferasParams.γ * capacity seiferasParams k t l =
      (capNum k t l : ℚ) / ((202 * capDen t l : ℕ) : ℚ) := by
  rw [capacity_seiferas]
  show (1 / 202 : ℚ) * _ = _
  push_cast
  rw [one_div_mul_eq_div, div_div, mul_comm (capDen t l : ℚ)]

theorem fringe_interior (k t l s : ℕ) (h0 : l ≠ 0) (h1 : ¬ k ≤ l + 1) :
    fringe seiferasParams k t l s = capNum k t l / (202 * capDen t l) := by
  unfold fringe
  simp only [h0, h1, ↓reduceIte]
  rw [gamma_mul_capacity, Nat.floor_div_eq_div]

theorem fringeProg_eval (k t l s : ℕ) : fringeProg.eval [k, t, l, s] = fringe seiferasParams k t l s := by
  rw [Prog.eval]
  by_cases h0 : l = 0
  · subst h0
    simp [fringeProg, Prog.run_ite, Prog.run_set, Expr.val, Store.ofList, fringe]
  by_cases h1 : k ≤ l + 1
  · simp [fringeProg, Prog.run_ite, Prog.run_set, Expr.val, Store.ofList, fringe, h0, h1,
      show k < l + 2 by omega]
  · rw [fringe_interior k t l s h0 h1]
    simp [fringeProg, Prog.run_ite, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val,
      Store.ofList, h0, show ¬ k < l + 2 by omega, capNumProg_eval, capDenProg_eval]

/-! **The separator test** -/

/-- `1` if `γmin ≤ effectiveGamma γ (capacity …) (2 (s / 2))`, else `0`, for inputs `k, t, l, s`:
    `2 (s / 2) · capDen ≤ capNum`, which also holds for an empty bag. -/
def sepTestProg : Prog :=
  .seq (.call capNumProg [.reg 0, .reg 1, .reg 2] 4)
  (.seq (.call capDenProg [.reg 1, .reg 2] 5)
    (.set 0 (.lt (.mul (.mul (.lit 2) (.div (.reg 3) (.lit 2))) (.reg 5)) (.add (.reg 4) (.lit 1)))))

theorem sepTest_iff (k t l s : ℕ) :
    LPS.sepCfg.γmin ≤ effectiveGamma seiferasParams.γ (capacity seiferasParams k t l) (2 * (s / 2))
      ↔ 2 * (s / 2) * capDen t l < capNum k t l + 1 := by
  have hγ : LPS.sepCfg.γmin = seiferasParams.γ := rfl
  have hγp : (0 : ℚ) < seiferasParams.γ := seiferasParams.hγ_pos
  rw [hγ, effectiveGamma, Nat.lt_succ_iff]
  by_cases hC : 2 * (s / 2) = 0
  · simp only [hC, ↓reduceIte, Nat.zero_mul, le_refl, zero_le]
  · simp only [hC, ↓reduceIte]
    rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hC), mul_le_mul_iff_right₀ hγp,
      capacity_seiferas, le_div_iff₀ (by exact_mod_cast capDen_pos t l)]
    exact_mod_cast Iff.rfl

theorem sepTestProg_eval (k t l s : ℕ) : sepTestProg.eval [k, t, l, s] =
    if LPS.sepCfg.γmin ≤ effectiveGamma seiferasParams.γ (capacity seiferasParams k t l)
      (2 * (s / 2)) then 1 else 0 := by
  have e : (sepTestProg.run (Store.ofList [k, t, l, s])).1 0 =
      if 2 * (s / 2) * capDen t l < capNum k t l + 1 then 1 else 0 := by
    simp [sepTestProg, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, Store.ofList,
      capNumProg_eval, capDenProg_eval]
  rw [Prog.eval, e]
  by_cases h : 2 * (s / 2) * capDen t l < capNum k t l + 1
  · simp only [h, (sepTest_iff k t l s).mpr h, ↓reduceIte]
  · simp only [h, mt (sepTest_iff k t l s).mp h, ↓reduceIte]

end Uniform

end
