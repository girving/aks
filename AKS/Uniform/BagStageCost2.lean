module
/-
  # One Stage of the Bag Tree: Costs of the Parameter and Depth Programs

  `lvlParam_cost`: a level's separator inputs cost at most `lvlCost k`, with registers below
  `2^(64 (k + 1))` (`SS`); `selL_lt`: the inputs are below that too. `depthCore_cost`: the
  maximum over the levels, given a bound `Gc` on the inner depth program `G` at each level's
  inputs; its registers stay below `2^(SS k + Gc + 1)` (the inner depths' bit lengths are at most
  their inputs' plus `Gc`, `Prog.size_eval_le`).
-/

public import AKS.Uniform.BagStageCost
public import AKS.Uniform.BagTablesCost
public import AKS.Uniform.Size

@[expose] public section

namespace Uniform

namespace BagStage

open BagPlace

variable {σ : Store}

/-- The register bound of the parameter programs: `64 (k + 1)` bits. -/
def SS (k : ℕ) : ℕ := 64 * (k + 1)

theorem bnd_mono {a b : ℕ} (h : Bnd a σ) (hab : a ≤ b) : Bnd b σ :=
  fun j ↦ (h j).trans_le (Nat.pow_le_pow_right (by norm_num) hab)

theorem placeS_le_SS (k : ℕ) : placeS k ≤ SS k := by unfold placeS SS; omega

theorem lt_SS {k x : ℕ} (h : x ≤ 3 * k + 3) : x < 2 ^ SS k :=
  (small_lt h).trans_le (Nat.pow_le_pow_right (by norm_num) (placeS_le_SS k))

theorem card_lt_SS (k t l : ℕ) : bagCard seiferasParams k t l < 2 ^ SS k :=
  (card_lt k t l).trans_le (Nat.pow_le_pow_right (by norm_num) (placeS_le_SS k))

theorem pow_lt_SS {k e : ℕ} (h : e < SS k) : 2 ^ e < 2 ^ SS k :=
  Nat.pow_lt_pow_right (by norm_num) h

/-- The inputs of a level's separator are below `2^SS`. -/
theorem selL_lt {k t l : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) :
    2 * (selL k t l).m < 2 ^ SS k ∧ (selL k t l).a < 2 ^ SS k ∧ (selL k t l).b < 2 ^ SS k := by
  have hc := card_lt (p := seiferasParams) k t l
  have hm : 2 * (bagCard seiferasParams k t l / 2) < 2 ^ placeS k :=
    lt_of_le_of_lt (Nat.mul_div_le _ _) hc
  refine ⟨hm.trans_le (Nat.pow_le_pow_right (by norm_num) (placeS_le_SS k)),
    lt_of_le_of_lt (capNum_le k t l) (pow_lt_SS (by unfold SS; omega)), ?_⟩
  show 202 * capDen t l * (2 * (bagCard seiferasParams k t l / 2)) < _
  have h1 : 202 * capDen t l < 2 ^ (8 + (10 * t + 2 * l)) := by
    rw [pow_add]
    have := capDen_le t l
    have : 202 * capDen t l ≤ 202 * 2 ^ (10 * t + 2 * l) := Nat.mul_le_mul_left _ this
    have : 0 < 2 ^ (10 * t + 2 * l) := by positivity
    norm_num; omega
  calc 202 * capDen t l * (2 * (bagCard seiferasParams k t l / 2))
      < 2 ^ (8 + (10 * t + 2 * l)) * 2 ^ placeS k := Nat.mul_lt_mul'' h1 hm
    _ = 2 ^ (8 + (10 * t + 2 * l) + placeS k) := by rw [pow_add 2 (8 + (10 * t + 2 * l))]
    _ < 2 ^ SS k := pow_lt_SS (by unfold SS placeS; omega)

/-- The cost bound of `lvlParam`. -/
def lvlCost (k : ℕ) : ℕ :=
  10 ^ 16 * (k + 1) ^ 8 + capNumCost (SS k) + capDenCost (SS k) + 12 * smallCost (SS k) + 10

theorem lvlParam_cost {k t l r : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) (hr : r < 2 ^ SS k) :
    lvlParam.cost [k, t, l, r] ≤ lvlCost k := by
  have hS : 11 ≤ SS k := by unfold SS; omega
  have hS1 : 1 ≤ SS k := by omega
  have hS2 : 2 ≤ SS k := by omega
  have hσ : Bnd (SS k) (Store.ofList [k, t, l, r]) :=
    bnd4 (lt_SS (by omega)) (lt_SS ht) (lt_SS (by omega)) hr
  have e0 : ([.reg 0, .reg 1, .reg 2] : List Expr).map (·.val (Store.ofList [k, t, l, r])) =
      [k, t, l] := rfl
  have c1 := call_step hS1 hσ (P := bagCardProg) (args := [.reg 0, .reg 1, .reg 2]) (dst := 4)
    (C := 10 ^ 16 * (k + 1) ^ 8) (bp_tinyAll hS2 (by decide))
    (by rw [e0]; exact bagCardProg_cost_poly ht hl) (by rw [e0, bagCardProg_eval]; exact card_lt_SS k t l)
  set σ₁ := ((Prog.call bagCardProg [.reg 0, .reg 1, .reg 2] 4).run
    (Store.ofList [k, t, l, r])).1 with hσ₁
  have g1 : ∀ i, i ≠ 4 → σ₁ i = Store.ofList [k, t, l, r] i := fun i hi ↦ call_fst_ne hi
  have v4 : σ₁ 4 = bagCard seiferasParams k t l := by
    rw [hσ₁, call_fst_self, e0, bagCardProg_eval]
  have b1 := set_step hS1 c1.2 (i := 4) (bp_tiny hS2 (e := .div (.reg 4) (.lit 2)) (by decide))
    (by simp only [Expr.val]; rw [v4]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (card_lt_SS k t l))
  set σ₂ := ((Prog.set 4 (.div (.reg 4) (.lit 2))).run σ₁).1 with hσ₂
  have g2 : ∀ i, i ≠ 4 → σ₂ i = Store.ofList [k, t, l, r] i := fun i hi ↦ by
    rw [hσ₂, Prog.run_set]; dsimp only; rw [Function.update_of_ne hi, g1 i hi]
  have v4' : σ₂ 4 = bagCard seiferasParams k t l / 2 := by
    rw [hσ₂, Prog.run_set]; dsimp only; rw [Function.update_self]; simp only [Expr.val, v4]
  have e2 : ([.reg 0, .reg 1, .reg 2] : List Expr).map (·.val σ₂) = [k, t, l] := by
    simp only [List.map_cons, List.map_nil, Expr.val, g2 0 (by omega), g2 1 (by omega),
      g2 2 (by omega)]; rfl
  have e2' : ([.reg 1, .reg 2] : List Expr).map (·.val σ₂) = [t, l] := by
    simp only [List.map_cons, List.map_nil, Expr.val, g2 1 (by omega), g2 2 (by omega)]; rfl
  have n1 := capNum_call hS b1.2 (k := k) (t := t) (l := l) 0 (bp_tinyAll hS2 (by decide)) e2
    (by unfold SS; omega)
  have d1 := capDen_call hS b1.2 (t := t) (l := l) 5 (bp_tinyAll hS2 (by decide)) e2'
    (by unfold SS; omega)
  set σ₃ := ((Prog.call capDenProg [.reg 1, .reg 2] 5).run σ₂).1 with hσ₃
  have s1 := set_step hS1 d1.2.1 (i := 0)
    (tiny_of hS (e := .mul (.mul (.lit 202) (.reg 5)) (.mul (.lit 2) (.reg 4))) (by decide)
      (by decide))
    (by
      simp only [Expr.val]
      rw [d1.2.2, hσ₃, call_fst_ne (by omega), v4']
      exact (selL_lt ht hl).2.2)
  have s0 := set_step hS1 b1.2 (i := 0) (bp_tiny hS2 (e := .reg 4) (by decide))
    (by simp only [Expr.val]; exact b1.2 4)
  simp only [List.length_cons, List.length_nil] at c1 n1 d1
  have q := seq_step ⟨d1.1, d1.2.1⟩ s1
  have i2 := ite_step hS1 b1.2 (bp_tiny hS2 (e := .eq (.reg 3) (.lit 1)) (by decide))
    (A := capNumCost (SS k) + capDenCost (SS k) + 4 * smallCost (SS k) + 3)
    (p := .call capNumProg [.reg 0, .reg 1, .reg 2] 0)
    (r := .seq (.call capDenProg [.reg 1, .reg 2] 5)
      (.set 0 (.mul (.mul (.lit 202) (.reg 5)) (.mul (.lit 2) (.reg 4)))))
    ⟨by omega, n1.2.1⟩ ⟨q.1.trans (by omega), q.2⟩
  have i1 := ite_step hS1 b1.2 (bp_tiny hS2 (e := .eq (.reg 3) (.lit 0)) (by decide))
    (A := capNumCost (SS k) + capDenCost (SS k) + 5 * smallCost (SS k) + 4)
    ⟨s0.1.trans (by omega), s0.2⟩ ⟨i2.1.trans (by omega), i2.2⟩
  have h := seq_step ⟨c1.1, c1.2⟩ (seq_step ⟨b1.1, b1.2⟩ i1)
  unfold Prog.cost
  rw [lvlParam]
  exact h.1.trans (by unfold lvlCost; omega)

end BagStage

end Uniform

end
