module
/-
  # The Run Merger's Programs: State Bits

  `stateBitProg` computes `stateBit D t a l τ s` (as `0` or `1`) from `D, t, a, l, τ, s`: it finds
  the level by `stageProg`, then evaluates the sorted state (`sortedProg`) or the cyclic interval
  of the merge in progress (`midProg`). `zeros` is in closed form (`zeros_eq`), with
  `min x y = x - (x - y)`, and the cyclic distance is `cyc S z p = (p + S - z) % S`.
-/

public import AKS.Uniform.RunsMath
public import AKS.Uniform.BitonicProg

@[expose] public section

namespace Uniform

/-! **Expressions** -/

/-- `min x y`, as `x - (x - y)`. -/
def minE (x y : Expr) : Expr := .sub x (.sub x y)

/-- `zeros D t i₀ i₁` in closed form. -/
def zerosE (D t i₀ i₁ : Expr) : Expr :=
  .add (.mul (.div (.add t (.lit 1)) D) (.sub (minE i₁ D) i₀))
    (.sub (minE (minE i₁ D) (.mod (.add t (.lit 1)) D)) i₀)

theorem zerosE_val (s : Store) (D t i₀ i₁ : Expr) (h : i₀.val s ≤ i₁.val s) :
    (zerosE D t i₀ i₁).val s = zeros (D.val s) (t.val s) (i₀.val s) (i₁.val s) := by
  rw [zeros_eq _ _ _ _ h]
  simp only [zerosE, minE, Expr.val, Nat.sub_sub_eq_min]

/-- `tri x`. -/
def triE (x : Expr) : Expr := .div (.mul x (.add x (.lit 1))) (.lit 2)

theorem triE_val (s : Store) (x : Expr) : (triE x).val s = tri (x.val s) := rfl

theorem toNat_decide (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem cyc_eq_mod {S z p : ℕ} (hz : z < S) (hp : p < S) : cyc S z p = (p + S - z) % S := by
  unfold cyc
  split_ifs with h
  · rw [show p + S - z = (p - z) + S by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-! **The sorted state** -/

/-- The output of `sortedProg`. -/
def sortedOut : Expr :=
  .sub (.lit 1) (.lt (.mod (.reg 4) (.reg 2))
    (zerosE (.reg 0) (.reg 1) (.mul (.div (.reg 4) (.reg 2)) (.reg 3))
      (.add (.mul (.div (.reg 4) (.reg 2)) (.reg 3)) (.reg 3))))

/-- `sortedBit` from inputs `D, t, H = 2^(a + j), p = 2^j, s`. -/
def sortedProg : Prog := .set 0 sortedOut

theorem sortedProg_eval (D t a j s : ℕ) :
    sortedProg.eval [D, t, 2 ^ (a + j), 2 ^ j, s] = (sortedBit D t a j s).toNat := by
  simp only [Prog.eval, sortedProg, Prog.run_set, Function.update_self]
  simp only [sortedOut, Expr.val]
  rw [zerosE_val _ _ _ _ _ (Nat.le_add_right _ _)]
  simp only [Expr.val, Store.ofList, List.getD_cons_zero, List.getD_cons_succ]
  unfold sortedBit halfZeros
  rw [toNat_decide, Nat.succ_mul]
  split_ifs with h1 h2 h2 <;> omega

theorem sortedProg_eval' {D t a j g s : ℕ} (h : a + j = g) :
    sortedProg.eval [D, t, 2 ^ g, 2 ^ j, s] = (sortedBit D t a j s).toNat := by
  subst h; exact sortedProg_eval D t a j s

/-! **A merge in progress** -/

/-- The output of `midProg`: whether the cyclic distance is below the interval's length. -/
def midOut : Expr :=
  .lt
    (.mod (.sub (.add (.mod (.reg 6) (.reg 4)) (.reg 4))
      (.mod (.add (.mul (.reg 8) (.lt (.reg 6) (.reg 2)))
        (.mul (.reg 9) (.sub (.lit 1) (.lt (.reg 6) (.reg 2))))) (.reg 4))) (.reg 4))
    (.sub (.reg 4) (.sub (.add (.reg 8) (.reg 9)) (.sub (.reg 6) (.mod (.reg 6) (.reg 4)))))

/-- `midBit` from inputs `D, t, H = 2^(a + j), p = 2^j, S = 2^(a + j + 1 - e), s`. Registers:
    `6 = off`, `7 = b₀` (the first run of the merge block), `8, 9` the zeros of its halves. -/
def midProg : Prog :=
  .seq (.set 6 (.mod (.reg 5) (.add (.reg 2) (.reg 2))))
  (.seq (.set 7 (.mul (.add (.div (.reg 5) (.add (.reg 2) (.reg 2)))
      (.div (.reg 5) (.add (.reg 2) (.reg 2)))) (.reg 3)))
  (.seq (.set 8 (zerosE (.reg 0) (.reg 1) (.reg 7) (.add (.reg 7) (.reg 3))))
  (.seq (.set 9 (zerosE (.reg 0) (.reg 1) (.add (.reg 7) (.reg 3))
      (.add (.add (.reg 7) (.reg 3)) (.reg 3))))
  (.set 0 midOut))))

theorem midProg_eval (D t a j e s : ℕ) :
    midProg.eval [D, t, 2 ^ (a + j), 2 ^ j, 2 ^ (a + j + 1 - e), s] =
      (midBit D t a j e s).toNat := by
  set σ := Store.ofList [D, t, 2 ^ (a + j), 2 ^ j, 2 ^ (a + j + 1 - e), s]
  set P := 2 ^ (a + j + 1)
  have hP : 2 ^ (a + j) + 2 ^ (a + j) = P := by rw [← two_mul, ← pow_succ']
  set off := s % P
  set b₀ := (s / P + s / P) * 2 ^ j
  set zl := zeros D t b₀ (b₀ + 2 ^ j)
  set zr := zeros D t (b₀ + 2 ^ j) (b₀ + 2 ^ j + 2 ^ j)
  set σ₁ := Function.update σ 6 off
  set σ₂ := Function.update σ₁ 7 b₀
  set σ₃ := Function.update σ₂ 8 zl
  set σ₄ := Function.update σ₃ 9 zr
  have r0 : ∀ i, i ∉ [6, 7, 8, 9] → σ₄ i = σ i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [σ₄, σ₃, σ₂, σ₁, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
  have e1 : ((Prog.set 6 (.mod (.reg 5) (.add (.reg 2) (.reg 2)))).run σ).1 = σ₁ := by
    simp only [Prog.run_set, Expr.val]
    rw [show σ 5 = s from rfl, show σ 2 = 2 ^ (a + j) from rfl, hP]
  have e2 : ((Prog.set 7 (.mul (.add (.div (.reg 5) (.add (.reg 2) (.reg 2)))
      (.div (.reg 5) (.add (.reg 2) (.reg 2)))) (.reg 3))).run σ₁).1 = σ₂ := by
    simp only [Prog.run_set, Expr.val]
    rw [show σ₁ 5 = s from rfl, show σ₁ 2 = 2 ^ (a + j) from rfl, show σ₁ 3 = 2 ^ j from rfl, hP]
  have e3 : ((Prog.set 8 (zerosE (.reg 0) (.reg 1) (.reg 7) (.add (.reg 7) (.reg 3)))).run σ₂).1
      = σ₃ := by
    simp only [Prog.run_set]
    rw [zerosE_val _ _ _ _ _ (by simp only [Expr.val]; omega)]
    rfl
  have e4 : ((Prog.set 9 (zerosE (.reg 0) (.reg 1) (.add (.reg 7) (.reg 3))
      (.add (.add (.reg 7) (.reg 3)) (.reg 3)))).run σ₃).1 = σ₄ := by
    simp only [Prog.run_set]
    rw [zerosE_val _ _ _ _ _ (by simp only [Expr.val]; omega)]
    rfl
  simp only [Prog.eval, midProg, Prog.run_seq]
  rw [e1, e2, e3, e4]
  simp only [Prog.run_set, Function.update_self, midOut, Expr.val]
  have v6 : σ₄ 6 = off := by simp [σ₄, σ₃, σ₂, σ₁]
  have v8 : σ₄ 8 = zl := by simp [σ₄, σ₃]
  have v9 : σ₄ 9 = zr := by simp [σ₄]
  simp only [v6, v8, v9, r0 2 (by simp), r0 4 (by simp)]
  simp only [σ, Store.ofList, List.getD_cons_zero, List.getD_cons_succ]
  unfold midBit halfZeros
  simp only
  set S := 2 ^ (a + j + 1 - e)
  have hS : 0 < S := by positivity
  have hb : s / 2 ^ (a + j + 1) = s / P := rfl
  have l1 : 2 * (s / P) * 2 ^ j = b₀ := by simp only [b₀]; ring
  have l2 : (2 * (s / P) + 1) * 2 ^ j = b₀ + 2 ^ j := by simp only [b₀]; ring
  have l3 : (2 * (s / P) + 1 + 1) * 2 ^ j = b₀ + 2 ^ j + 2 ^ j := by simp only [b₀]; ring
  rw [hb, l1, l2, l3]
  change (if _ then 1 else 0) = (decide (cyc S ((if off < 2 ^ (a + j) then zl else zr) % S)
    (off % S) < S - min S (zl + zr - (off - off % S)))).toNat
  rw [toNat_decide, cyc_eq_mod (Nat.mod_lt _ hS) (Nat.mod_lt _ hS),
    show S - min S (zl + zr - (off - off % S)) = S - (zl + zr - (off - off % S)) by omega]
  by_cases ho : off < 2 ^ (a + j) <;> simp [ho]

theorem midProg_eval' {D t a j g e s : ℕ} (h : a + j = g) :
    midProg.eval [D, t, 2 ^ g, 2 ^ j, 2 ^ (g + 1 - e), s] = (midBit D t a j e s).toNat := by
  subst h; exact midProg_eval D t a j e s

/-! **The state bit** -/

/-- `stateBit D t a l τ s` from inputs `D, t, a, l, τ, s`. Registers: `6 = g` (the stage),
    `7 = e` (the layer in the stage), `8 = 2^g`, `9 = 2^(g - a)`, `10 = 2^(g + 1 - e)`. -/
def stateBitProg : Prog :=
  .seq (.call stageProg [.add (.reg 2) (.reg 3), .add (triE (.reg 2)) (.reg 4)] 6)
  (.seq (.set 7 (.sub (.add (triE (.reg 2)) (.reg 4)) (triE (.reg 6))))
  (.seq (.call pow2Prog [.reg 6] 8)
  (.seq (.call pow2Prog [.sub (.reg 6) (.reg 2)] 9)
  (.ite (.eq (.reg 7) (.lit 0))
    (.call sortedProg [.reg 0, .reg 1, .reg 8, .reg 9, .reg 5] 0)
    (.seq (.call pow2Prog [.sub (.add (.reg 6) (.lit 1)) (.reg 7)] 10)
      (.call midProg [.reg 0, .reg 1, .reg 8, .reg 9, .reg 10, .reg 5] 0))))))

variable {D R a l : ℕ}

theorem stateBitProg_eval (t : ℕ) {τ : ℕ} (hτ : τ < (runsMasks a l).length) (s : ℕ) :
    stateBitProg.eval [D, t, a, l, τ, s] = (stateBit D t a l τ s).toNat := by
  obtain ⟨ha, -, -, -⟩ := stage_facts hτ
  set g := stage (a + l) (tri a + τ)
  set e := tri a + τ - tri g
  set σ := Store.ofList [D, t, a, l, τ, s]
  set σ₁ := Function.update σ 6 g
  set σ₂ := Function.update σ₁ 7 e
  set σ₃ := Function.update σ₂ 8 (2 ^ g)
  set σ₄ := Function.update σ₃ 9 (2 ^ (g - a))
  have e1 : ((Prog.call stageProg [.add (.reg 2) (.reg 3), .add (triE (.reg 2)) (.reg 4)] 6).run σ).1
      = σ₁ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val, triE_val]
    rw [stageProg_eval]; rfl
  have e2 : ((Prog.set 7 (.sub (.add (triE (.reg 2)) (.reg 4)) (triE (.reg 6)))).run σ₁).1 = σ₂ := by
    simp only [Prog.run_set, Expr.val, triE_val]
    rfl
  have e3 : ((Prog.call pow2Prog [.reg 6] 8).run σ₂).1 = σ₃ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val]
    rw [show σ₂ 6 = g by simp [σ₂, σ₁], pow2Prog_eval]
  have e4 : ((Prog.call pow2Prog [.sub (.reg 6) (.reg 2)] 9).run σ₃).1 = σ₄ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val]
    rw [show σ₃ 6 = g by simp [σ₃, σ₂, σ₁], show σ₃ 2 = a by simp [σ₃, σ₂, σ₁, σ, Store.ofList],
      pow2Prog_eval]
  have w0 : σ₄ 0 = D := by simp [σ₄, σ₃, σ₂, σ₁, σ, Store.ofList]
  have w1 : σ₄ 1 = t := by simp [σ₄, σ₃, σ₂, σ₁, σ, Store.ofList]
  have w5 : σ₄ 5 = s := by simp [σ₄, σ₃, σ₂, σ₁, σ, Store.ofList]
  have w6 : σ₄ 6 = g := by simp [σ₄, σ₃, σ₂, σ₁]
  have w7 : σ₄ 7 = e := by simp [σ₄, σ₃, σ₂]
  have w8 : σ₄ 8 = 2 ^ g := by simp [σ₄, σ₃]
  have w9 : σ₄ 9 = 2 ^ (g - a) := by simp [σ₄]
  have hg : a + (g - a) = g := by omega
  simp only [Prog.eval, stateBitProg, Prog.run_seq]
  rw [e1, e2, e3, e4, Prog.run_ite]
  simp only [Expr.val, w7]
  rw [show stateBit D t a l τ s = if e = 0 then sortedBit D t a (g - a) s
    else midBit D t a (g - a) e s from rfl]
  by_cases he : e = 0
  · simp only [he, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val, w0, w1, w5, w8, w9, Function.update_self]
    exact sortedProg_eval' hg
  · simp only [he, ↓reduceIte, ne_eq, not_true_eq_false, Prog.run_seq]
    set σ₅ := Function.update σ₄ 10 (2 ^ (g + 1 - e))
    have e5 : ((Prog.call pow2Prog [.sub (.add (.reg 6) (.lit 1)) (.reg 7)] 10).run σ₄).1 = σ₅ := by
      rw [Prog.run_call']
      simp only [List.map_cons, List.map_nil, Expr.val, w6, w7, pow2Prog_eval]
      rfl
    rw [e5, Prog.run_call']
    have x : ∀ i, i ≠ 10 → σ₅ i = σ₄ i := fun i hi ↦ Function.update_of_ne hi _ _
    simp only [List.map_cons, List.map_nil, Expr.val, x 0 (by omega), x 1 (by omega),
      x 8 (by omega), x 9 (by omega), x 5 (by omega), w0, w1, w5, w8, w9,
      show σ₅ 10 = 2 ^ (g + 1 - e) by simp [σ₅], Function.update_self]
    exact midProg_eval' hg

end Uniform

end
