module
/-
  # The Cost of One Stage of the Bag Sizes

  `cellProg_cost`, `innerBody_cost` and `outerBody_cost`: one entry, one level and one stage of
  `bagCardProg`, on stores whose registers stay below `2^S₀`. The rows are numbers below
  `B^(k + 1) = 2^((k + 1)^2)`, so `S₀` must exceed `(k + 1)^2`.
-/

public import AKS.Uniform.BagCard
public import AKS.Uniform.BagTablesCost

@[expose] public section

namespace Uniform

variable {S₀ : ℕ} {σ : Store}

theorem set_fst_self {i : ℕ} {e : Expr} : ((Prog.set i e).run σ).1 i = e.val σ := by
  rw [Prog.run_set]; exact Function.update_self _ _ _

/-- The new entry is at most `3B`. -/
theorem cellE_lt {B : ℕ} (τ : Store) (h6 : τ 6 < B) (h7 : τ 7 < B) (hB : 4 * B < 2 ^ S₀) :
    cellE.val τ < 2 ^ S₀ := by
  have hm : τ 5 / τ 4 % τ 3 % 2 ≤ 1 := by omega
  have he : (Expr.eq (.reg 2) (.lit 0)).val τ ≤ 1 := by simp only [Expr.val]; exact ite_01_le
  have hp := Nat.mul_le_mul he hm
  show 2 * (τ 6 - 2 * (τ 6 / 2 - τ 8)) + (Expr.eq (.reg 2) (.lit 0)).val τ *
    (τ 5 / τ 4 % τ 3 % 2) + (τ 7 / 2 - τ 9) < 2 ^ S₀
  omega

def cellCost (S₀ : ℕ) : ℕ :=
  smallCost S₀ + 1 + (smallCost S₀ + 1 + (fringeCost S₀ + 4 * smallCost S₀ + 1 +
    (fringeCost S₀ + 4 * smallCost S₀ + 1 + (smallCost S₀ + 1))))

theorem cellProg_cost (hS : 11 ≤ S₀) {k τ l B P R : ℕ} (h : k + 10 * τ + 6 * (l + 1) < S₀)
    (hB : 0 < B) (hB4 : 4 * B < 2 ^ S₀) (hP : P < 2 ^ S₀) (hR : R < 2 ^ S₀) :
    cellProg.cost [k, τ, l, B, P, R] ≤ cellCost S₀ ∧ cellProg.eval [k, τ, l, B, P, R] < 2 ^ S₀ := by
  have hS1 : 1 ≤ S₀ := by omega
  have hS2 : S₀ < 2 ^ S₀ := Nat.lt_two_pow_self
  have b0 : Bnd S₀ (Store.ofList [k, τ, l, B, P, R]) := ofList_lt (by simp; omega)
  have c1 := set_step hS1 b0 (i := 6)
    (e := .mod (.div (.reg 5) (.mul (.reg 4) (.reg 3))) (.reg 3))
    (tiny_of hS (by decide) (by decide)) (by
      show R / (P * B) % B < 2 ^ S₀
      have := Nat.mod_lt (R / (P * B)) hB; omega)
  have c2 := set_step hS1 c1.2 (i := 7)
    (e := .mod (.div (.reg 5) (.div (.reg 4) (.reg 3))) (.reg 3))
    (tiny_of hS (by decide) (by decide)) (by
      show R / (P / B) % B < 2 ^ S₀
      have := Nat.mod_lt (R / (P / B)) hB
      omega)
  have u6 : ((Prog.set 7 (.mod (.div (.reg 5) (.div (.reg 4) (.reg 3))) (.reg 3))).run
      ((Prog.set 6 (.mod (.div (.reg 5) (.mul (.reg 4) (.reg 3))) (.reg 3))).run
        (Store.ofList [k, τ, l, B, P, R])).1).1 6 < B := by
    rw [set_fst_ne (by omega), set_fst_self]; exact Nat.mod_lt _ hB
  have u7 : ((Prog.set 7 (.mod (.div (.reg 5) (.div (.reg 4) (.reg 3))) (.reg 3))).run
      ((Prog.set 6 (.mod (.div (.reg 5) (.mul (.reg 4) (.reg 3))) (.reg 3))).run
        (Store.ofList [k, τ, l, B, P, R])).1).1 7 < B := by
    rw [set_fst_self]
    simp only [Expr.val]
    rw [set_fst_ne (j := 3) (i := 6) (by omega)]; exact Nat.mod_lt _ hB
  have fr : ∀ j, j < 6 → ((Prog.set 7 (.mod (.div (.reg 5) (.div (.reg 4) (.reg 3))) (.reg 3))).run
      ((Prog.set 6 (.mod (.div (.reg 5) (.mul (.reg 4) (.reg 3))) (.reg 3))).run
        (Store.ofList [k, τ, l, B, P, R])).1).1 j = Store.ofList [k, τ, l, B, P, R] j :=
    fun j hj ↦ by rw [set_fst_ne (by omega), set_fst_ne (by omega)]
  have c3 := call_step hS1 c2.2 (P := fringeProg) (dst := 8)
    (args := [.reg 0, .reg 1, .add (.reg 2) (.lit 1), .reg 6]) (C := fringeCost S₀)
    (tiny_cons (tiny_reg 0) (tiny_cons (tiny_reg 1) (tiny_cons (tiny_of hS (by decide) (by decide))
      (tiny_cons (tiny_reg 6) tiny_nil))))
    (by
      simp only [List.map_cons, List.map_nil, Expr.val]
      rw [fr 0 (by omega), fr 1 (by omega), fr 2 (by omega)]
      exact (fringeProg_cost hS h (c2.2 6)).1)
    (by
      simp only [List.map_cons, List.map_nil, Expr.val]
      rw [fr 0 (by omega), fr 1 (by omega), fr 2 (by omega)]
      exact (fringeProg_cost hS h (c2.2 6)).2)
  have c4 := call_step hS1 c3.2 (P := fringeProg) (dst := 9)
    (args := [.reg 0, .reg 1, .sub (.reg 2) (.lit 1), .reg 7]) (C := fringeCost S₀)
    (tiny_cons (tiny_reg 0) (tiny_cons (tiny_reg 1) (tiny_cons (tiny_of hS (by decide) (by decide))
      (tiny_cons (tiny_reg 7) tiny_nil))))
    (by
      simp only [List.map_cons, List.map_nil, Expr.val]
      rw [call_fst_ne (j := 0) (dst := 8) (by omega), call_fst_ne (j := 1) (dst := 8) (by omega),
        call_fst_ne (j := 2) (dst := 8) (by omega), call_fst_ne (j := 7) (dst := 8) (by omega),
        fr 0 (by omega), fr 1 (by omega), fr 2 (by omega)]
      exact (fringeProg_cost hS (by show k + 10 * τ + 6 * (l - 1) < S₀; omega) (c2.2 7)).1)
    (by
      simp only [List.map_cons, List.map_nil, Expr.val]
      rw [call_fst_ne (j := 0) (dst := 8) (by omega), call_fst_ne (j := 1) (dst := 8) (by omega),
        call_fst_ne (j := 2) (dst := 8) (by omega), call_fst_ne (j := 7) (dst := 8) (by omega),
        fr 0 (by omega), fr 1 (by omega), fr 2 (by omega)]
      exact (fringeProg_cost hS (by show k + 10 * τ + 6 * (l - 1) < S₀; omega) (c2.2 7)).2)
  have c5 := set_step hS1 c4.2 (i := 0) (e := cellE) (tiny_of hS (by decide) (by decide))
    (cellE_lt _ (by rw [call_fst_ne (by omega), call_fst_ne (by omega)]; exact u6)
      (by rw [call_fst_ne (by omega), call_fst_ne (by omega)]; exact u7) hB4)
  have hh := seq_step c1 (seq_step c2 (seq_step c3 (seq_step c4 c5)))
  simp only [List.length_cons, List.length_nil] at hh
  exact ⟨le_trans hh.1 (by unfold cellCost; omega), hh.2 0⟩

/-! **One level and one stage** -/

theorem rowB_lt {k j : ℕ} (hj : j ≤ k + 1) (hsq : (k + 1) * (k + 1) < S₀) :
    (2 ^ (k + 1)) ^ j < 2 ^ S₀ := by
  rw [← pow_mul]; exact two_pow_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hj) hsq)

theorem row_lt (k τ j : ℕ) (hj : j ≤ k + 1) (hsq : (k + 1) * (k + 1) < S₀) :
    rowEnc (bagCard seiferasParams k τ) (2 ^ (k + 1)) j < 2 ^ S₀ :=
  lt_trans (rowEnc_lt j (fun i _ ↦ bagCard_lt k τ i)) (rowB_lt hj hsq)

def innerCost (S₀ : ℕ) : ℕ :=
  cellCost S₀ + 6 * smallCost S₀ + 1 + (smallCost S₀ + 1 + (smallCost S₀ + 1 + (smallCost S₀ + 1)))

theorem innerBody_cost (hS : 11 ≤ S₀) {k τ j : ℕ} (hτ : k + 10 * τ + 6 * (k + 1) < S₀)
    (hsq : (k + 1) * (k + 1) < S₀) (hσ : Bnd S₀ σ) (h0 : σ 0 = k) (h3 : σ 3 = 2 ^ (k + 1))
    (h4 : σ 4 = rowEnc (bagCard seiferasParams k τ) (2 ^ (k + 1)) (k + 1)) (h5 : σ 5 = τ)
    (h6 : σ 6 = rowEnc (bagCard seiferasParams k (τ + 1)) (2 ^ (k + 1)) j)
    (h7 : σ 7 = (2 ^ (k + 1)) ^ j) (h8 : σ 8 = j) (hj : j ≤ k) :
    (innerBody.run σ).2 ≤ innerCost S₀ ∧ Bnd S₀ (innerBody.run σ).1 := by
  have hS1 : 1 ≤ S₀ := by omega
  have hS2 : S₀ < 2 ^ S₀ := Nat.lt_two_pow_self
  have hB4 : 4 * 2 ^ (k + 1) < 2 ^ S₀ := by
    rw [show 4 * 2 ^ (k + 1) = 2 ^ (k + 3) by ring]; exact two_pow_lt (x := k + 3) (by omega)
  have hm : [Expr.reg 0, .reg 5, .reg 8, .reg 3, .reg 7, .reg 4].map (·.val σ) =
      [k, τ, j, 2 ^ (k + 1), (2 ^ (k + 1)) ^ j,
        rowEnc (bagCard seiferasParams k τ) (2 ^ (k + 1)) (k + 1)] := by
    simp only [List.map_cons, List.map_nil, Expr.val, h0, h3, h4, h5, h7, h8]
  have cc := cellProg_cost hS (k := k) (τ := τ) (l := j) (by omega) (Nat.two_pow_pos _) hB4
    (rowB_lt (j := j) (by omega) hsq) (row_lt k τ (k + 1) le_rfl hsq)
  have c1 := call_step hS1 hσ (P := cellProg) (dst := 9)
    (args := [.reg 0, .reg 5, .reg 8, .reg 3, .reg 7, .reg 4]) (C := cellCost S₀)
    (tiny_cons (tiny_reg 0) (tiny_cons (tiny_reg 5) (tiny_cons (tiny_reg 8) (tiny_cons (tiny_reg 3)
      (tiny_cons (tiny_reg 7) (tiny_cons (tiny_reg 4) tiny_nil))))))
    (by rw [hm]; exact cc.1) (by rw [hm]; exact cc.2)
  have v9 : ((Prog.call cellProg [.reg 0, .reg 5, .reg 8, .reg 3, .reg 7, .reg 4] 9).run σ).1 9 =
      bagCard seiferasParams k (τ + 1) j := by
    rw [call_fst_self, hm, cellProg_bag k τ j hj]
  have c2 := set_step hS1 c1.2 (i := 6) (e := .add (.reg 6) (.mul (.reg 9) (.reg 7)))
    (tiny_of hS (by decide) (by decide)) (by
      simp only [Expr.val]
      rw [call_fst_ne (j := 6) (dst := 9) (by omega), call_fst_ne (j := 7) (dst := 9) (by omega),
        v9, h6, h7]
      have := row_lt k (τ + 1) (j + 1) (by omega) hsq
      rw [rowEnc] at this
      exact this)
  have c3 := set_step hS1 c2.2 (i := 7) (e := .mul (.reg 7) (.reg 3))
    (tiny_of hS (by decide) (by decide)) (by
      simp only [Expr.val]
      rw [set_fst_ne (j := 7) (i := 6) (by omega), set_fst_ne (j := 3) (i := 6) (by omega),
        call_fst_ne (j := 7) (dst := 9) (by omega), call_fst_ne (j := 3) (dst := 9) (by omega),
        h7, h3, ← pow_succ]
      exact rowB_lt (by omega) hsq)
  have c4 := set_step hS1 c3.2 (i := 8) (e := .add (.reg 8) (.lit 1))
    (tiny_of hS (by decide) (by decide)) (by
      simp only [Expr.val]
      rw [set_fst_ne (j := 8) (i := 7) (by omega), set_fst_ne (j := 8) (i := 6) (by omega),
        call_fst_ne (j := 8) (dst := 9) (by omega), h8]
      omega)
  have hh := seq_step c1 (seq_step c2 (seq_step c3 c4))
  simp only [List.length_cons, List.length_nil] at hh
  exact ⟨le_trans hh.1 (by unfold innerCost; omega), hh.2⟩

def outerCost (S₀ k : ℕ) : ℕ :=
  smallCost S₀ + 1 + (smallCost S₀ + 1 + (smallCost S₀ + 1 + ((k + 1) * (innerCost S₀ + 1) +
    smallCost S₀ + 1 + (smallCost S₀ + 1 + (smallCost S₀ + 1)))))

theorem outerBody_cost (hS : 11 ≤ S₀) {k τ : ℕ} (hτ : k + 10 * τ + 6 * (k + 1) < S₀)
    (hsq : (k + 1) * (k + 1) < S₀) (hσ : Bnd S₀ σ) (h0 : σ 0 = k) (h3 : σ 3 = 2 ^ (k + 1))
    (h4 : σ 4 = rowEnc (bagCard seiferasParams k τ) (2 ^ (k + 1)) (k + 1)) (h5 : σ 5 = τ) :
    (outerBody.run σ).2 ≤ outerCost S₀ k ∧ Bnd S₀ (outerBody.run σ).1 := by
  have hS1 : 1 ≤ S₀ := by omega
  have hS2 : S₀ < 2 ^ S₀ := Nat.lt_two_pow_self
  have c1 := set_step hS1 hσ (i := 6) (e := .lit 0) (tiny_of hS (by decide) (by decide))
    (by show 0 < 2 ^ S₀; positivity)
  have c2 := set_step hS1 c1.2 (i := 7) (e := .lit 1) (tiny_of hS (by decide) (by decide))
    (show 1 < 2 ^ S₀ from lit_lt hS (by norm_num))
  have c3 := set_step hS1 c2.2 (i := 8) (e := .lit 0) (tiny_of hS (by decide) (by decide))
    (by show 0 < 2 ^ S₀; positivity)
  have r : ∀ i, i ≠ 6 → i ≠ 7 → i ≠ 8 → resetStore σ i = σ i := fun i a b c ↦ by
    simp [resetStore, a, b, c]
  have fr : ∀ j i, i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → (innerStep^[j] (resetStore σ)) i = σ i :=
    fun j i a b c d ↦ by rw [innerStep_iter_ne _ a b c d, r i a b c]
  have q0 : resetStore σ 0 = k := by rw [r 0 (by omega) (by omega) (by omega), h0]
  have q3 : resetStore σ 3 = 2 ^ (k + 1) := by rw [r 3 (by omega) (by omega) (by omega), h3]
  have q4 := r 4 (by omega) (by omega) (by omega)
  have q5 : resetStore σ 5 = τ := by rw [r 5 (by omega) (by omega) (by omega), h5]
  have inv := innerStep_iter k τ (resetStore σ) q0 q3 (by rw [q4, h4]) q5
    (by simp [resetStore]) (by simp [resetStore]) (by simp [resetStore])
  have step : ∀ j ≤ k, Bnd S₀ (innerStep^[j] (resetStore σ)) →
      (innerBody.run (innerStep^[j] (resetStore σ))).2 ≤ innerCost S₀ ∧
        Bnd S₀ (innerBody.run (innerStep^[j] (resetStore σ))).1 := fun j hj hb ↦ by
    obtain ⟨g6, g7, g8⟩ := inv j (by omega)
    exact innerBody_cost hS hτ hsq hb
      (by rw [fr j 0 (by omega) (by omega) (by omega) (by omega), h0])
      (by rw [fr j 3 (by omega) (by omega) (by omega) (by omega), h3])
      (by rw [fr j 4 (by omega) (by omega) (by omega) (by omega), h4])
      (by rw [fr j 5 (by omega) (by omega) (by omega) (by omega), h5]) g6 g7 g8 hj
  have hB : ∀ j ≤ k + 1, Bnd S₀ (innerStep^[j] (resetStore σ)) := by
    intro j hj
    induction j with
    | zero => exact c3.2
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (step j (by omega) (ih (by omega))).2
  have hv : Expr.val ((Prog.set 8 (.lit 0)).run ((Prog.set 7 (.lit 1)).run
      ((Prog.set 6 (.lit 0)).run σ).1).1).1 (.add (.reg 0) (.lit 1)) = k + 1 := by
    show resetStore σ 0 + 1 = k + 1; rw [q0]
  have c4 := loop_step hS1 c3.2 (n := .add (.reg 0) (.lit 1)) (body := innerBody)
    (f := innerStep) (fun _ ↦ rfl) (tiny_of hS (by decide) (by decide)) (N := k + 1)
    (c := innerCost S₀) (le_of_eq hv)
    (fun j hj ↦ (step j (by have : j < k + 1 := hv ▸ hj; omega) (hB j (by
      have : j < k + 1 := hv ▸ hj; omega))).1)
    (by rw [hv]; exact hB _ le_rfl)
  have v5 : (innerStep^[k + 1] (resetStore σ)) 5 = τ := by
    rw [fr _ 5 (by omega) (by omega) (by omega) (by omega), h5]
  have c5 := set_step hS1 c4.2 (i := 4) (e := .reg 6) (tiny_reg 6) (c4.2 6)
  have c6 := set_step hS1 c5.2 (i := 5) (e := .add (.reg 5) (.lit 1))
    (tiny_of hS (by decide) (by decide)) (by
      simp only [Expr.val]
      rw [set_fst_ne (j := 5) (i := 4) (by omega), Prog.run_loop]
      dsimp only
      rw [Prog.iter_fst _ innerStep (fun _ ↦ rfl)]
      rw [hv]
      change (innerStep^[k + 1] (resetStore σ)) 5 + 1 < 2 ^ S₀
      rw [v5]
      omega)
  have hh := seq_step c1 (seq_step c2 (seq_step c3 (seq_step c4 (seq_step c5 c6))))
  exact ⟨le_trans hh.1 (by unfold outerCost; omega), hh.2⟩

end Uniform

end
