module
/-
  # Bag Sizes as a Program

  `bagCardProg`: `bagCard seiferasParams k t l` for inputs `k, t, l`. The recurrence for stage
  `t + 1` reads levels `l - 1, l, l + 1` of stage `t`, so the program keeps the whole row of
  stage `t` as one number `rowEnc (bagCard … t) B (k + 1)` in base `B = 2^(k + 1)` (sizes are at
  most `2^k`), and builds the next row level by level (`cellProg`, `cellProg_bag`).
-/

public import AKS.Uniform.BagTables
public import AKS.Uniform.BagRow

@[expose] public section

namespace Uniform

/-! **One entry of the next row** -/

/-- The new size of a bag at level `l`, for inputs `k, τ, l, B, P, R` with `P = B^l` and `R`
    the row of stage `τ`: two children's parent parts, the root's own parent part, and the
    parent's child part. -/
def cellE : Expr :=
  .add (.add (.mul (.lit 2) (.sub (.reg 6) (.mul (.lit 2) (.sub (.div (.reg 6) (.lit 2)) (.reg 8)))))
      (.mul (.eq (.reg 2) (.lit 0)) (.mod (.mod (.div (.reg 5) (.reg 4)) (.reg 3)) (.lit 2))))
    (.sub (.div (.reg 7) (.lit 2)) (.reg 9))

/-- Inputs `k, τ, l, B, P, R`; registers `6, 7` hold the sizes at levels `l + 1` and `l - 1`,
    `8, 9` their fringes. -/
def cellProg : Prog :=
  .seq (.set 6 (.mod (.div (.reg 5) (.mul (.reg 4) (.reg 3))) (.reg 3)))
  (.seq (.set 7 (.mod (.div (.reg 5) (.div (.reg 4) (.reg 3))) (.reg 3)))
  (.seq (.call fringeProg [.reg 0, .reg 1, .add (.reg 2) (.lit 1), .reg 6] 8)
  (.seq (.call fringeProg [.reg 0, .reg 1, .sub (.reg 2) (.lit 1), .reg 7] 9)
    (.set 0 cellE))))

theorem cellProg_eval (k τ l B P R : ℕ) : cellProg.eval [k, τ, l, B, P, R] =
    2 * splitParentCard (R / (P * B) % B) (fringe seiferasParams k τ (l + 1) (R / (P * B) % B))
    + (if l = 0 then R / P % B % 2 else 0)
    + splitChildCard (R / (P / B) % B) (fringe seiferasParams k τ (l - 1) (R / (P / B) % B)) := by
  rw [Prog.eval]
  by_cases hl : l = 0
  · simp [cellProg, cellE, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, Store.ofList,
      fringeProg_eval, splitParentCard, splitChildCard, hl]
  · simp [cellProg, cellE, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, Store.ofList,
      fringeProg_eval, splitParentCard, splitChildCard, hl]

theorem bagCard_succ (p : Params) (k t l : ℕ) : bagCard p k (t + 1) l =
    rebagCard k (bagCard p k t) (fun l' ↦ fringe p k t l' (bagCard p k t l')) l := rfl

/-- The entry formula of `cellProg` is the recurrence. -/
theorem cell_math (k τ l : ℕ) (hl : l ≤ k) :
    2 * splitParentCard (bagCard seiferasParams k τ (l + 1))
        (fringe seiferasParams k τ (l + 1) (bagCard seiferasParams k τ (l + 1)))
      + (if l = 0 then bagCard seiferasParams k τ l % 2 else 0)
      + splitChildCard (if l = 0 then 0 else bagCard seiferasParams k τ (l - 1))
        (fringe seiferasParams k τ (l - 1) (if l = 0 then 0 else bagCard seiferasParams k τ (l - 1)))
      = bagCard seiferasParams k (τ + 1) l := by
  rw [bagCard_succ]
  unfold rebagCard
  dsimp only
  have hch : 2 * splitParentCard (bagCard seiferasParams k τ (l + 1))
      (fringe seiferasParams k τ (l + 1) (bagCard seiferasParams k τ (l + 1))) =
      if l + 1 ≤ k then 2 * splitParentCard (bagCard seiferasParams k τ (l + 1))
        (fringe seiferasParams k τ (l + 1) (bagCard seiferasParams k τ (l + 1))) else 0 := by
    by_cases h : l + 1 ≤ k
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, bagCard_above_k seiferasParams k τ (l + 1) (by omega),
        splitParentCard_zero_left, Nat.mul_zero]
  rw [Nat.add_assoc]
  congr 1
  by_cases l0 : l = 0
  · subst l0
    have hf : ∀ t s, fringe seiferasParams k t 0 s = 0 := fun _ _ ↦ by simp [fringe]
    simp [hf, splitParentCard_zero, splitChildCard_zero_left]
  · simp [l0]

theorem bagCard_lt (k τ i : ℕ) : bagCard seiferasParams k τ i < 2 ^ (k + 1) := by
  have h1 := bagCard_le_bagSize seiferasParams k τ i
  have h2 : bagSize k i ≤ 2 ^ k := Nat.div_le_self _ _
  have h3 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- Entry `j` of the row of stage `τ`. -/
theorem bag_digit (k τ j : ℕ) :
    rowEnc (bagCard seiferasParams k τ) (2 ^ (k + 1)) (k + 1) / (2 ^ (k + 1)) ^ j % 2 ^ (k + 1) =
      bagCard seiferasParams k τ j := by
  rw [rowEnc_digit (Nat.two_pow_pos _) _ (fun i _ ↦ bagCard_lt k τ i)]
  split_ifs with h
  · rfl
  · exact (bagCard_above_k _ _ _ _ (by omega)).symm

theorem cellProg_bag (k τ l : ℕ) (hl : l ≤ k) :
    cellProg.eval [k, τ, l, 2 ^ (k + 1), (2 ^ (k + 1)) ^ l,
      rowEnc (bagCard seiferasParams k τ) (2 ^ (k + 1)) (k + 1)] =
      bagCard seiferasParams k (τ + 1) l := by
  rw [cellProg_eval, ← pow_succ, bag_digit, bag_digit]
  rw [← cell_math k τ l hl]
  have hB : 1 < 2 ^ (k + 1) := Nat.one_lt_two_pow (by omega)
  by_cases l0 : l = 0
  · subst l0
    rw [pow_zero, Nat.div_eq_of_lt hB, Nat.div_zero, Nat.zero_mod]
    simp only [↓reduceIte]
  · have e : (2 ^ (k + 1)) ^ l / 2 ^ (k + 1) = (2 ^ (k + 1)) ^ (l - 1) := by
      rw [show l = l - 1 + 1 by omega, pow_succ, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
        Nat.add_sub_cancel]
    rw [e, bag_digit]
    simp only [l0, ↓reduceIte]

/-! **Building the next row** -/

/-- One level: registers `0 = k, 3 = B, 4 = R` (old row), `5 = τ`, `6` the new row so far,
    `7 = B^l`, `8 = l`. -/
def innerBody : Prog :=
  .seq (.call cellProg [.reg 0, .reg 5, .reg 8, .reg 3, .reg 7, .reg 4] 9)
  (.seq (.set 6 (.add (.reg 6) (.mul (.reg 9) (.reg 7))))
  (.seq (.set 7 (.mul (.reg 7) (.reg 3)))
    (.set 8 (.add (.reg 8) (.lit 1)))))

/-- One stage: build the next row over the `k + 1` levels, then replace the row. -/
def outerBody : Prog :=
  .seq (.set 6 (.lit 0))
  (.seq (.set 7 (.lit 1))
  (.seq (.set 8 (.lit 0))
  (.seq (.loop (.add (.reg 0) (.lit 1)) innerBody)
  (.seq (.set 4 (.reg 6))
    (.set 5 (.add (.reg 5) (.lit 1)))))))

/-- `B = 2^(k + 1)`, the row of stage `0`, and the stage counter. -/
def bagPre : Prog :=
  .seq (.call pow2Prog [.add (.reg 0) (.lit 1)] 3)
  (.seq (.call pow2Prog [.reg 0] 4)
    (.set 5 (.lit 0)))

/-- Entry `l` of the row. -/
def bagPost : Prog :=
  .seq (.call ipowProg [.reg 3, .reg 2] 10)
    (.set 0 (.mod (.div (.reg 4) (.reg 10)) (.reg 3)))

/-- `bagCard seiferasParams k t l` for inputs `k, t, l`. -/
def bagCardProg : Prog :=
  .seq bagPre (.seq (.loop (.reg 1) outerBody) bagPost)

def innerStep (σ : Store) : Store := (innerBody.run σ).1

def outerStep (σ : Store) : Store := (outerBody.run σ).1

theorem innerStep_6 (σ : Store) :
    innerStep σ 6 = σ 6 + cellProg.eval [σ 0, σ 5, σ 8, σ 3, σ 7, σ 4] * σ 7 := by
  simp [innerStep, innerBody, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val]

theorem innerStep_7 (σ : Store) : innerStep σ 7 = σ 7 * σ 3 := by
  simp [innerStep, innerBody, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val]

theorem innerStep_8 (σ : Store) : innerStep σ 8 = σ 8 + 1 := by
  simp [innerStep, innerBody, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val]

theorem innerStep_ne (σ : Store) {i : ℕ} (h6 : i ≠ 6) (h7 : i ≠ 7) (h8 : i ≠ 8) (h9 : i ≠ 9) :
    innerStep σ i = σ i := by
  simp [innerStep, innerBody, Prog.run_seq, Prog.run_set, Prog.run_call', h6, h7, h8, h9]

theorem innerStep_iter_ne (σ : Store) {i : ℕ} (h6 : i ≠ 6) (h7 : i ≠ 7) (h8 : i ≠ 8)
    (h9 : i ≠ 9) : ∀ j, (innerStep^[j] σ) i = σ i
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', innerStep_ne _ h6 h7 h8 h9, innerStep_iter_ne σ h6 h7 h8 h9 j]

/-- The inner loop builds the row of stage `τ + 1`. -/
theorem innerStep_iter (k τ : ℕ) (σ : Store) (h0 : σ 0 = k) (h3 : σ 3 = 2 ^ (k + 1))
    (h4 : σ 4 = rowEnc (bagCard seiferasParams k τ) (2 ^ (k + 1)) (k + 1)) (h5 : σ 5 = τ)
    (h6 : σ 6 = 0) (h7 : σ 7 = 1) (h8 : σ 8 = 0) :
    ∀ j ≤ k + 1, (innerStep^[j] σ) 6 = rowEnc (bagCard seiferasParams k (τ + 1)) (2 ^ (k + 1)) j ∧
      (innerStep^[j] σ) 7 = (2 ^ (k + 1)) ^ j ∧ (innerStep^[j] σ) 8 = j
  | 0, _ => ⟨h6, by rw [pow_zero]; exact h7, h8⟩
  | j + 1, hj => by
    obtain ⟨g6, g7, g8⟩ := innerStep_iter k τ σ h0 h3 h4 h5 h6 h7 h8 j (by omega)
    have f : ∀ i, i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → (innerStep^[j] σ) i = σ i :=
      fun i a b c d ↦ innerStep_iter_ne σ a b c d j
    rw [Function.iterate_succ_apply', innerStep_6, innerStep_7, innerStep_8, g6, g7, g8, f 0 (by omega) (by omega) (by omega)
      (by omega), f 3 (by omega) (by omega) (by omega) (by omega), f 4 (by omega) (by omega)
      (by omega) (by omega), f 5 (by omega) (by omega) (by omega) (by omega), h0, h3, h4, h5,
      cellProg_bag k τ j (by omega)]
    exact ⟨by rw [rowEnc], (pow_succ _ _).symm, rfl⟩

/-- The registers the inner loop starts from. -/
def resetStore (σ : Store) : Store :=
  Function.update (Function.update (Function.update σ 6 0) 7 1) 8 0

theorem outerStep_eq (σ : Store) : outerStep σ =
    Function.update (Function.update (innerStep^[σ 0 + 1] (resetStore σ)) 4
      ((innerStep^[σ 0 + 1] (resetStore σ)) 6)) 5 ((innerStep^[σ 0 + 1] (resetStore σ)) 5 + 1) := by
  simp only [outerStep, outerBody, Prog.run_seq, Prog.run_set, Prog.run_loop,
    Prog.iter_fst _ innerStep (fun _ ↦ rfl)]
  rfl

/-- One stage replaces the row of stage `τ` by that of stage `τ + 1`. -/
theorem outerStep_inv (k τ : ℕ) (σ : Store) (h0 : σ 0 = k) (h3 : σ 3 = 2 ^ (k + 1))
    (h4 : σ 4 = rowEnc (bagCard seiferasParams k τ) (2 ^ (k + 1)) (k + 1)) (h5 : σ 5 = τ) :
    (∀ i, i < 4 → outerStep σ i = σ i) ∧
      outerStep σ 4 = rowEnc (bagCard seiferasParams k (τ + 1)) (2 ^ (k + 1)) (k + 1) ∧
      outerStep σ 5 = τ + 1 := by
  have r : ∀ i, i ≠ 6 → i ≠ 7 → i ≠ 8 → resetStore σ i = σ i := fun i a b c ↦ by
    simp [resetStore, a, b, c]
  have f : ∀ i, i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → (innerStep^[k + 1] (resetStore σ)) i = σ i :=
    fun i a b c d ↦ by rw [innerStep_iter_ne _ a b c d, r i a b c]
  have g := innerStep_iter k τ (resetStore σ) (by rw [r 0 (by omega) (by omega) (by omega), h0])
    (by rw [r 3 (by omega) (by omega) (by omega), h3])
    (by rw [r 4 (by omega) (by omega) (by omega), h4])
    (by rw [r 5 (by omega) (by omega) (by omega), h5])
    (by simp [resetStore]) (by simp [resetStore]) (by simp [resetStore]) (k + 1) le_rfl
  rw [outerStep_eq, h0]
  refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      f i (by omega) (by omega) (by omega) (by omega)]
  · rw [Function.update_of_ne (by omega), Function.update_self, g.1]
  · rw [Function.update_self, f 5 (by omega) (by omega) (by omega) (by omega), h5]

theorem outerStep_iter (k : ℕ) (σ : Store) (h0 : σ 0 = k) (h3 : σ 3 = 2 ^ (k + 1))
    (h4 : σ 4 = rowEnc (bagCard seiferasParams k 0) (2 ^ (k + 1)) (k + 1)) (h5 : σ 5 = 0) :
    ∀ τ, (∀ i, i < 4 → (outerStep^[τ] σ) i = σ i) ∧
      (outerStep^[τ] σ) 4 = rowEnc (bagCard seiferasParams k τ) (2 ^ (k + 1)) (k + 1) ∧
      (outerStep^[τ] σ) 5 = τ
  | 0 => ⟨fun _ _ ↦ rfl, h4, h5⟩
  | τ + 1 => by
    obtain ⟨g, g4, g5⟩ := outerStep_iter k σ h0 h3 h4 h5 τ
    obtain ⟨f, f4, f5⟩ := outerStep_inv k τ _ (by rw [g 0 (by omega), h0])
      (by rw [g 3 (by omega), h3]) g4 g5
    rw [Function.iterate_succ_apply']
    exact ⟨fun i hi ↦ by rw [f i hi, g i hi], f4, f5⟩

theorem bagPre_facts (k t l : ℕ) :
    (bagPre.run (Store.ofList [k, t, l])).1 0 = k ∧ (bagPre.run (Store.ofList [k, t, l])).1 1 = t ∧
    (bagPre.run (Store.ofList [k, t, l])).1 2 = l ∧
    (bagPre.run (Store.ofList [k, t, l])).1 3 = 2 ^ (k + 1) ∧
    (bagPre.run (Store.ofList [k, t, l])).1 4 = 2 ^ k ∧ (bagPre.run (Store.ofList [k, t, l])).1 5 = 0 := by
  simp [bagPre, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, Store.ofList, pow2Prog_eval]

theorem bagPost_val (σ : Store) : (bagPost.run σ).1 0 = σ 4 / σ 3 ^ σ 2 % σ 3 := by
  simp [bagPost, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, ipowProg_eval]

theorem rowEnc_bagCard_zero (k : ℕ) :
    rowEnc (bagCard seiferasParams k 0) (2 ^ (k + 1)) (k + 1) = 2 ^ k :=
  rowEnc_single (fun i hi ↦ by obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩; rfl) k

theorem bagCardProg_eval (k t l : ℕ) : bagCardProg.eval [k, t, l] = bagCard seiferasParams k t l := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := bagPre_facts k t l
  set σ := (bagPre.run (Store.ofList [k, t, l])).1
  have e : bagCardProg.eval [k, t, l] = (bagPost.run (outerStep^[σ 1] σ)).1 0 := by
    simp only [Prog.eval, bagCardProg, Prog.run_seq, Prog.run_loop,
      Prog.iter_fst _ outerStep (fun _ ↦ rfl)]
    rfl
  obtain ⟨g, g4, -⟩ := outerStep_iter k σ p0 p3 (by rw [p4, rowEnc_bagCard_zero]) p5 t
  rw [e, bagPost_val, p1, g4, g 3 (by omega), g 2 (by omega), p3, p2, bag_digit]

end Uniform

end
