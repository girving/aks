module
/-
  # The Cost of the Stage Count

  `numStagesProg_cost`: on input `k`, with `S₀ ≥ 40 (k + 1)`, `numStagesProg` costs at most
  `3 (k + 1)` passes of `nsBodyCost S₀`; `numStagesProg_cost_poly`: at most `10^14 (k + 1)^4`.
-/

public import AKS.Uniform.BagStages
public import AKS.Uniform.BagTablesCost

@[expose] public section

namespace Uniform

variable {S₀ : ℕ} {σ : Store}

def nsBodyCost (S₀ : ℕ) : ℕ :=
  capNumCost S₀ + 3 * smallCost S₀ + 1 +
    (capDenCost S₀ + 2 * smallCost S₀ + 1 + (smallCost S₀ + 1 + (smallCost S₀ + 1)))

/-- One pass of the stage count, at stage `j < 3k + 3`. -/
theorem nsBody_cost (hS : 11 ≤ S₀) {k j : ℕ} (hk : 40 * (k + 1) ≤ S₀) (hσ : Bnd S₀ σ)
    (h0 : σ 0 = k) (h1 : σ 1 ≤ j) (h2 : σ 2 = j) (hj : j < 3 * k + 3) :
    (nsBody.run σ).2 ≤ nsBodyCost S₀ ∧ Bnd S₀ (nsBody.run σ).1 := by
  have hS2 : S₀ < 2 ^ S₀ := Nat.lt_two_pow_self
  have c1 := capNum_call hS hσ 3 (k := k) (t := j) (l := k - 2)
    (args := [.reg 0, .reg 2, .sub (.reg 0) (.lit 2)])
    (tiny_cons (tiny_reg 0) (tiny_cons (tiny_reg 2)
      (tiny_cons (tiny_of hS (by decide) (by decide)) tiny_nil)))
    (by simp [Expr.val, h0, h2]) (by omega)
  have c2 := capDen_call hS c1.2.1 4 (t := j) (l := k - 2)
    (args := [.reg 2, .sub (.reg 0) (.lit 2)])
    (tiny_cons (tiny_reg 2) (tiny_cons (tiny_of hS (by decide) (by decide)) tiny_nil))
    (by
      simp only [List.map_cons, List.map_nil, Expr.val]
      rw [call_fst_ne (j := 2) (dst := 3) (by omega), call_fst_ne (j := 0) (dst := 3) (by omega),
        h0, h2]) (by omega)
  have c3 := set_step (by omega) c2.2.1 (i := 1) (e := .add (.reg 1) (.sub (.lit 1)
      (.lt (.mul (.lit 16) (.reg 3)) (.mul (.lit 1225) (.reg 4)))))
    (tiny_of hS (by decide) (by decide)) (by
      simp only [Expr.val]
      rw [call_fst_ne (j := 1) (dst := 4) (by omega), call_fst_ne (j := 1) (dst := 3) (by omega)]
      omega)
  have c4 := set_step (by omega) c3.2 (i := 2) (e := .add (.reg 2) (.lit 1))
    (tiny_of hS (by decide) (by decide)) (by
      simp only [Expr.val]
      rw [set_fst_ne (by omega), call_fst_ne (j := 2) (dst := 4) (by omega),
        call_fst_ne (j := 2) (dst := 3) (by omega)]
      omega)
  have h := seq_step ⟨c1.1, c1.2.1⟩ (seq_step ⟨c2.1, c2.2.1⟩ (seq_step c3 c4))
  simp only [List.length_cons, List.length_nil] at h
  exact ⟨le_trans h.1 (by unfold nsBodyCost; omega), h.2⟩

theorem numStagesProg_cost (hS : 11 ≤ S₀) {k : ℕ} (hk : 40 * (k + 1) ≤ S₀) :
    numStagesProg.cost [k] ≤ smallCost S₀ + 1 + (smallCost S₀ + 1 +
      ((3 * k + 3) * (nsBodyCost S₀ + 1) + smallCost S₀ + 1 + (smallCost S₀ + 1))) := by
  have hS1 : 1 ≤ S₀ := by omega
  have hS2 : S₀ < 2 ^ S₀ := Nat.lt_two_pow_self
  have b0 : Bnd S₀ (Store.ofList [k]) := ofList_lt (by simp; omega)
  have c1 := set_step hS1 b0 (i := 1) (e := .lit 0) (tiny_of hS (by decide) (by decide))
    (by show 0 < 2 ^ S₀; positivity)
  have c2 := set_step hS1 c1.2 (i := 2) (e := .lit 0) (tiny_of hS (by decide) (by decide))
    (by show 0 < 2 ^ S₀; positivity)
  set σ₁ := ((Prog.set 2 (.lit 0)).run ((Prog.set 1 (.lit 0)).run (Store.ofList [k])).1).1
  have inv := nsStep_iter k σ₁ rfl rfl rfl
  have hB : ∀ j ≤ 3 * k + 3, Bnd S₀ (nsStep^[j] σ₁) := by
    intro j hj
    induction j with
    | zero => exact c2.2
    | succ j ih =>
      obtain ⟨g0, g2, g1⟩ := inv j
      rw [Function.iterate_succ_apply']
      exact (nsBody_cost hS hk (ih (by omega)) g0 (by rw [g1]; omega) g2 (by omega)).2
  have c3 := loop_step hS1 c2.2 (n := .add (.mul (.lit 3) (.reg 0)) (.lit 3)) (body := nsBody)
    (f := nsStep) (fun _ ↦ rfl) (tiny_of hS (by decide) (by decide)) (N := 3 * k + 3)
    (c := nsBodyCost S₀) le_rfl
    (fun j hj ↦ by
      have hj' : j < 3 * k + 3 := hj
      obtain ⟨g0, g2, g1⟩ := inv j
      exact (nsBody_cost hS hk (hB j (by omega)) g0 (by rw [g1]; omega) g2 hj').1)
    (hB _ le_rfl)
  have c4 := set_step hS1 c3.2 (i := 0) (e := .reg 1) (tiny_reg 1) (c3.2 1)
  exact (seq_step c1 (seq_step c2 (seq_step c3 c4))).1

theorem numStagesProg_cost_poly (k : ℕ) : numStagesProg.cost [k] ≤ 10 ^ 14 * (k + 1) ^ 4 := by
  have c := numStagesProg_cost (S₀ := 64 * (k + 1)) (by omega) (k := k) (by omega)
  obtain ⟨s1, -, -⟩ := smallCost_le (64 * (k + 1))
  have hf := fringeCost_le (64 * (k + 1))
  have hU := cube_le k
  set U := (64 * (k + 1) + 1) ^ 3
  have hN : nsBodyCost (64 * (k + 1)) + 1 ≤ 7 * 10 ^ 7 * U := by
    have : nsBodyCost (64 * (k + 1)) ≤ fringeCost (64 * (k + 1)) := by
      unfold nsBodyCost fringeCost capCost; omega
    have : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
    omega
  have a : (3 * k + 3) * (nsBodyCost (64 * (k + 1)) + 1) ≤ 3 * (k + 1) * (7 * 10 ^ 7 * U) :=
    Nat.mul_le_mul (by omega) hN
  have b : 3 * (k + 1) * (7 * 10 ^ 7 * U) ≤ 3 * (k + 1) * (7 * 10 ^ 7 * (274625 * (k + 1) ^ 3)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hU)
  have e : 3 * (k + 1) * (7 * 10 ^ 7 * (274625 * (k + 1) ^ 3)) = 57671250000000 * (k + 1) ^ 4 := by
    ring
  have x : (k + 1) ^ 3 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

end Uniform

end
