module
/-
  # The Number of Stages as a Program

  `numStagesProg`: `numStages seiferasParams k` for input `k`. Stage `j` fails the convergence
  test `γc · capacity(j, k - 2) < 1` exactly when `j < numStages` (`lt_numStages_iff`), and the
  test is `16 · capNum < 1225 · capDen` (`conv_iff`), so the program counts the failing stages
  among `j < 3k + 3 ≥ numStages` (`numStages_le`).
-/

public import AKS.Uniform.BagTables

@[expose] public section

namespace Uniform

/-! **The convergence test** -/

theorem capacity_le_of_le (p : Params) (k l : ℕ) {N j : ℕ} (h : N ≤ j) :
    capacity p k j l ≤ capacity p k N l := by
  unfold capacity
  have hν := pow_le_pow_of_le_one p.hν_pos.le p.hν_lt.le h
  have hA : (0 : ℚ) ≤ p.A ^ l := pow_nonneg (by linarith [p.hA]) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν (by positivity)) hA

theorem lt_numStages_iff (p : Params) (k j : ℕ) :
    j < numStages p k ↔ 1 ≤ p.γc * capacity p k j (k - 2) := by
  refine ⟨numStages_pre p k j, fun h ↦ ?_⟩
  by_contra hj
  have h1 := numStages_hconv_clc p k
  have h2 := capacity_le_of_le p k (k - 2) (not_lt.mp hj)
  have h3 := mul_le_mul_of_nonneg_left h2 p.γc_pos.le
  linarith

theorem gammaC_seiferas : seiferasParams.γc = 16 / 1225 := by
  show max (1 / 202 : ℚ) (1 / (35 / 4 : ℚ) ^ 2) = 16 / 1225
  norm_num

theorem conv_iff (k j m : ℕ) :
    seiferasParams.γc * capacity seiferasParams k j m < 1 ↔ 16 * capNum k j m < 1225 * capDen j m := by
  rw [gammaC_seiferas, capacity_seiferas, mul_div_assoc',
    div_lt_one (by exact_mod_cast capDen_pos j m), div_mul_eq_mul_div,
    div_lt_iff₀ (by norm_num : (0 : ℚ) < 1225), mul_comm (capDen j m : ℚ)]
  norm_cast

theorem fails_iff (k j : ℕ) :
    1225 * capDen j (k - 2) ≤ 16 * capNum k j (k - 2) ↔ j < numStages seiferasParams k := by
  rw [lt_numStages_iff, ← not_lt, ← not_lt, conv_iff]

theorem numStages_le (k : ℕ) : numStages seiferasParams k ≤ 3 * k + 3 := by
  by_cases hk : 2 ≤ k
  · have := numStages_add_two_le seiferasParams k (3 * k) hk (by omega)
      (by show 58 * k ≤ 25 * (3 * k); omega)
    omega
  · have h : numStages seiferasParams k ≤ 0 := by
      apply numStages_le_of_conv
      rw [conv_iff]
      interval_cases k <;> decide
    omega

/-! **The program** -/

/-- One pass at stage `j` (register `2`): count it in register `1` if it fails the test. -/
def nsBody : Prog :=
  .seq (.call capNumProg [.reg 0, .reg 2, .sub (.reg 0) (.lit 2)] 3)
  (.seq (.call capDenProg [.reg 2, .sub (.reg 0) (.lit 2)] 4)
  (.seq (.set 1 (.add (.reg 1) (.sub (.lit 1)
      (.lt (.mul (.lit 16) (.reg 3)) (.mul (.lit 1225) (.reg 4))))))
    (.set 2 (.add (.reg 2) (.lit 1)))))

/-- `numStages seiferasParams k` for input `k`. -/
def numStagesProg : Prog :=
  .seq (.set 1 (.lit 0)) (.seq (.set 2 (.lit 0))
  (.seq (.loop (.add (.mul (.lit 3) (.reg 0)) (.lit 3)) nsBody) (.set 0 (.reg 1))))

/-- A pass as a store map. -/
def nsStep (σ : Store) : Store := (nsBody.run σ).1

theorem nsStep_0 (σ : Store) : nsStep σ 0 = σ 0 := by
  simp [nsStep, nsBody, Prog.run_seq, Prog.run_set, Prog.run_call']

theorem nsStep_2 (σ : Store) : nsStep σ 2 = σ 2 + 1 := by
  simp [nsStep, nsBody, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val]

theorem nsStep_1 (σ : Store) : nsStep σ 1 =
    σ 1 + if 1225 * capDen (σ 2) (σ 0 - 2) ≤ 16 * capNum (σ 0) (σ 2) (σ 0 - 2) then 1 else 0 := by
  simp [nsStep, nsBody, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, capNumProg_eval,
    capDenProg_eval]
  split_ifs <;> omega

theorem nsStep_iter (k : ℕ) (σ : Store) (h0 : σ 0 = k) (h1 : σ 1 = 0) (h2 : σ 2 = 0) :
    ∀ j, (nsStep^[j] σ) 0 = k ∧ (nsStep^[j] σ) 2 = j ∧
      (nsStep^[j] σ) 1 = min j (numStages seiferasParams k)
  | 0 => ⟨h0, h2, by show σ 1 = _; rw [h1, Nat.zero_min]⟩
  | j + 1 => by
    obtain ⟨g0, g2, g1⟩ := nsStep_iter k σ h0 h1 h2 j
    rw [Function.iterate_succ_apply', nsStep_0, nsStep_2, nsStep_1, g0, g1, g2]
    refine ⟨rfl, rfl, ?_⟩
    by_cases h : j < numStages seiferasParams k
    · simp only [(fails_iff k j).mpr h, ↓reduceIte]; omega
    · simp only [mt (fails_iff k j).mp h, ↓reduceIte]; omega

theorem numStagesProg_eval (k : ℕ) : numStagesProg.eval [k] = numStages seiferasParams k := by
  have e : numStagesProg.eval [k] = (nsStep^[3 * k + 3]
      (Function.update (Function.update (Store.ofList [k]) 1 0) 2 0)) 1 := by
    simp only [Prog.eval, numStagesProg, Prog.run_seq, Prog.run_set, Prog.run_loop,
      Prog.iter_fst _ nsStep (fun _ ↦ rfl)]
    rfl
  rw [e, (nsStep_iter k _ rfl rfl rfl (3 * k + 3)).2.2]
  have := numStages_le k
  omega

end Uniform

end
