module
/-
  # The Bag Placement Oracle: Cost of the Moves

  The descent keeps `cl ≤ k`, `cx < 2^cl` and `st ≤ w` (`descStep_good`), so every register the
  move `moveP` writes is at most `4 (k + 1) placeW k < 2^(placeS k)` (`lt_placeS4`), whichever
  branch is taken. `moveP_cost`: at most `16` units, `ownProg_cost`: at most `640 (k + 1)`.
-/

public import AKS.Uniform.BagPlaceCost3

@[expose] public section

namespace Uniform

namespace BagPlace

variable {p : Params}

/-- The descent's state stays in range. -/
def CostGood (k w : ℕ) (d : DState) : Prop := d.cl ≤ k ∧ d.cx < 2 ^ d.cl ∧ d.st ≤ w

theorem descStep_good {k t w : ℕ} {d : DState} (h : CostGood k w d) :
    CostGood k w (descStep p k t w d) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold descStep
  by_cases hd : d.done
  · simp only [hd, ↓reduceIte]; exact ⟨h1, h2, h3⟩
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  by_cases hL : bagN p k t (d.cl + 1) = 0
  · simp only [hL, ↓reduceIte]; exact ⟨h1, h2, h3⟩
  have hk : d.cl + 1 ≤ k := by
    by_contra hc; exact hL (bagN_of_lt p k (by omega))
  have hp : 2 ^ (d.cl + 1) = 2 * 2 ^ d.cl := by rw [pow_succ]; ring
  simp only [hL, ↓reduceIte, descMove]
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem lt_placeS4 {k x : ℕ} (h : x ≤ 4 * ((k + 1) * placeW k)) : x < 2 ^ placeS k := by
  have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (k + 1) * placeW k ≤ 2 ^ k * (3 * 2 ^ (5 * k)) :=
    Nat.mul_le_mul h1 (by unfold placeW; omega)
  have h4 : 2 ^ k * 2 ^ (5 * k) * 2 ^ 8 ≤ 2 ^ placeS k := by
    rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold placeS; omega)
  have h5 : 0 < 2 ^ k * 2 ^ (5 * k) := by positivity
  nlinarith

section
variable {k : ℕ} {σ : Store}

theorem set_small (hσ : Bnd (placeS k) σ) {i : ℕ} {e : Expr} (he : e.nodes ≤ 100 ∧ e.maxLit ≤ 2)
    (hv : e.val σ ≤ 4 * ((k + 1) * placeW k)) :
    ((Prog.set i e).run σ).2 ≤ smallCost (placeS k) + 1 ∧ Bnd (placeS k) ((Prog.set i e).run σ).1 :=
  set_step (by have := two_le_placeS k; omega) hσ (bp_tiny (two_le_placeS k) he) (lt_placeS4 hv)

/-- The facts the move needs: `cl ≤ k`, `cx < 2^k`, `st ≤ 2^k`, and `L`, `a`, `m` bounded. -/
def MoveOk (k : ℕ) (σ : Store) : Prop :=
  σ 2 < 2 ^ k ∧ σ 3 ≤ k ∧ σ 4 < 2 ^ k ∧ σ 5 ≤ 2 ^ k ∧ σ 7 ≤ placeW k ∧ σ 9 ≤ (k + 1) * placeW k ∧
    σ 10 ≤ placeW k

theorem W_facts (k : ℕ) : 2 ^ k ≤ placeW k ∧ placeW k ≤ (k + 1) * placeW k ∧ k + 1 ≤ placeW k :=
  ⟨pow_le_placeW k, le_placeW le_rfl, Nat.lt_of_lt_of_le Nat.lt_two_pow_self (pow_le_placeW k)⟩

theorem leftP_cost (hσ : Bnd (placeS k) σ) (h : MoveOk k σ) :
    (leftP.run σ).2 ≤ 3 * (smallCost (placeS k) + 1) ∧ Bnd (placeS k) (leftP.run σ).1 := by
  obtain ⟨-, h3, h4, h5, -, h9, -⟩ := h
  obtain ⟨w1, w2, w3⟩ := W_facts k
  have a1 := set_small (i := 3) (e := .add (.reg 3) (.lit 1)) hσ (by decide)
    (by simp only [Expr.val]; omega)
  have a2 := set_small (i := 4) (e := .mul (.lit 2) (.reg 4)) a1.2 (by decide)
    (by simp [Expr.val]; omega)
  have a3 := set_small (i := 5) (e := .add (.reg 5) (.reg 9)) a2.2 (by decide)
    (by simp [Expr.val]; omega)
  rw [leftP, Prog.run_seq, Prog.run_seq]
  exact ⟨by have := a1.1; have := a2.1; have := a3.1; dsimp only; omega, a3.2⟩

theorem rightP_cost (hσ : Bnd (placeS k) σ) (h : MoveOk k σ) :
    (rightP.run σ).2 ≤ 3 * (smallCost (placeS k) + 1) ∧ Bnd (placeS k) (rightP.run σ).1 := by
  obtain ⟨-, h3, h4, h5, h7, h9, h10⟩ := h
  obtain ⟨w1, w2, w3⟩ := W_facts k
  have a1 := set_small (i := 3) (e := .add (.reg 3) (.lit 1)) hσ (by decide)
    (by simp only [Expr.val]; omega)
  have a2 := set_small (i := 4) (e := .add (.mul (.lit 2) (.reg 4)) (.lit 1)) a1.2 (by decide)
    (by simp [Expr.val]; omega)
  have a3 := set_small (i := 5) (e := .add (.reg 5) (.add (.add (.reg 9) (.reg 7)) (.reg 10)))
    a2.2 (by decide) (by simp [Expr.val]; omega)
  rw [rightP, Prog.run_seq, Prog.run_seq]
  exact ⟨by have := a1.1; have := a2.1; have := a3.1; dsimp only; omega, a3.2⟩

theorem two_set_cost (hσ : Bnd (placeS k) σ) {i : ℕ} {e : Expr} (he : e.nodes ≤ 100 ∧ e.maxLit ≤ 2)
    (hv : e.val σ ≤ 4 * ((k + 1) * placeW k)) :
    ((Prog.seq (.set i e) (.set 6 (.lit 1))).run σ).2 ≤ 3 * (smallCost (placeS k) + 1) ∧
      Bnd (placeS k) ((Prog.seq (.set i e) (.set 6 (.lit 1))).run σ).1 := by
  have a1 := set_small hσ (i := i) he hv
  have a2 := set_small (i := 6) (e := .lit 1) a1.2 (by decide) (by
    obtain ⟨-, w2, w3⟩ := W_facts k; simp only [Expr.val]; omega)
  rw [Prog.run_seq]
  exact ⟨by have := a1.1; have := a2.1; dsimp only; omega, a2.2⟩

theorem ar_m (x : ℕ) : 3 * (x + 1) ≤ 3 * (x + 1) + x + 1 := by omega

theorem ar_l (x : ℕ) : 3 * (x + 1) ≤ 3 * (x + 1) + x + 1 + x + 1 := by omega

theorem ar_c (x : ℕ) : x + 1 ≤ 3 * (x + 1) + x + 1 + x + 1 + x + 1 := by omega

theorem ar_d (x : ℕ) : x + 1 + (3 * (x + 1) + x + 1 + x + 1 + x + 1 + x + 1) ≤ 16 * (x + 1) := by
  omega

theorem moveP_cost (hσ : Bnd (placeS k) σ) (h : MoveOk k σ) :
    (moveP.run σ).2 ≤ 16 * (smallCost (placeS k) + 1) ∧ Bnd (placeS k) (moveP.run σ).1 := by
  have hS : 1 ≤ placeS k := by have := two_le_placeS k; omega
  obtain ⟨w1, w2, w3⟩ := W_facts k
  have a0 := set_small (i := 11) (e := .sub (.reg 2) (.reg 5)) hσ (by decide)
    (by simp only [Expr.val]; have := h.1; omega)
  set τ := ((Prog.set 11 (.sub (.reg 2) (.reg 5))).run σ).1 with hτ
  have hτ' : MoveOk k τ := by
    obtain ⟨h2, h3, h4, h5, h7, h9, h10⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hτ, h2, h3, h4, h5, h7, h9, h10]
  have hb := a0.2
  have L := leftP_cost hb hτ'
  have R := rightP_cost hb hτ'
  obtain ⟨-, h3, h4, h5, h7, h9, h10⟩ := hτ'
  have M : (midP.run τ).2 ≤ 3 * (smallCost (placeS k) + 1) ∧ Bnd (placeS k) (midP.run τ).1 :=
    two_set_cost hb (i := 5) (e := .add (.reg 5) (.reg 7)) (by decide)
    (by simp only [Expr.val]; omega)
  have T : (topP.run τ).2 ≤ 3 * (smallCost (placeS k) + 1) ∧ Bnd (placeS k) (topP.run τ).1 :=
    two_set_cost hb (i := 5) (e := .add (.reg 5) (.mul (.lit 2) (.reg 7))) (by decide)
    (by simp only [Expr.val]; omega)
  have D := set_small (i := 6) (e := .lit 1) hb (by decide) (by simp only [Expr.val]; omega)
  have i4 := ite_step hS hb
    (bp_tiny (two_le_placeS k) (e := .lt (.reg 11) (.add (.add (.reg 9) (.mul (.lit 2) (.reg 7)))
      (.reg 10))) (by decide)) (p := rightP) (r := topP) (A := 3 * (smallCost (placeS k) + 1)) R T
  have i3 := ite_step hS hb
    (bp_tiny (two_le_placeS k) (e := .lt (.reg 11) (.add (.add (.reg 9) (.reg 7)) (.reg 10)))
      (by decide)) (p := midP) (A := 3 * (smallCost (placeS k) + 1) + smallCost (placeS k) + 1)
    ⟨M.1.trans (ar_m _), M.2⟩ i4
  have i2 := ite_step hS hb
    (bp_tiny (two_le_placeS k) (e := .lt (.reg 11) (.add (.reg 9) (.reg 7))) (by decide))
    (p := leftP) (A := 3 * (smallCost (placeS k) + 1) + smallCost (placeS k) + 1 + smallCost (placeS k) + 1)
    ⟨L.1.trans (ar_l _), L.2⟩ i3
  have i1 := ite_step hS hb
    (bp_tiny (two_le_placeS k) (e := .lt (.reg 11) (.reg 9)) (by decide))
    (p := .set 6 (.lit 1)) (A := 3 * (smallCost (placeS k) + 1) + smallCost (placeS k) + 1 + smallCost (placeS k) + 1 +
      smallCost (placeS k) + 1)
    ⟨D.1.trans (ar_c _), D.2⟩ i2
  rw [moveP, Prog.run_seq, ← hτ]
  exact ⟨(Nat.add_le_add a0.1 i1.1).trans (ar_d _), i1.2⟩

end

end BagPlace

end Uniform

end
