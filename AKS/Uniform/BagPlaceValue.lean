module
/-
  # The Bag Placement Oracle: Values of the Programs

  Each program of `BagPlaceProg.lean` computes its spec of `BagPlace.lean`, for any inputs:
  `cardGProg_eval`, `fProg_eval`, `hProg_eval`, `topProg_eval`, `mProg_eval`, `aProg_eval`,
  `nProg_eval`, and for the descent `placeLevelProg_eval`, `placeIdxProg_eval`,
  `placeRankProg_eval` (in `BagPlaceDesc.lean`). Loops are proved through invariants indexed by
  the pass (`loop_inv`).
-/

public import AKS.Uniform.BagPlaceProg

@[expose] public section

namespace Uniform

namespace BagPlace

variable {p : Params} (CP : CardProg p) (FP : FringeProg p)

/-! **Tables** -/

theorem cardGProg_eval (k u l : ℕ) : (cardGProg CP.prog).eval [k, u, l] = bagCard p k u l := by
  by_cases h : k < l
  · rw [bagCard_above_k p k u l h]
    simp [Prog.eval, cardGProg, Prog.run_ite, Expr.val, Store.ofList, h]
  · rw [Prog.eval]
    simp [cardGProg, Prog.run_ite, Prog.run_call', Expr.val, Store.ofList, h, args3, CP.eval_eq]

theorem cfProg_3 (k u l : ℕ) :
    ((cfProg CP.prog FP.prog).run (Store.ofList [k, u, l])).1 3 = bagCard p k u l := by
  simp [cfProg, Prog.run_seq, Prog.run_call', args3, Expr.val, cardGProg_eval, Store.ofList]

theorem cfProg_4 (k u l : ℕ) :
    ((cfProg CP.prog FP.prog).run (Store.ofList [k, u, l])).1 4 = bagF p k u l := by
  simp [cfProg, Prog.run_seq, Prog.run_call', args3, Expr.val, cardGProg_eval, Store.ofList,
    FP.eval_eq, bagF]

theorem fProg_eval (k u l : ℕ) : (fProg CP.prog FP.prog).eval [k, u, l] = bagF p k u l := by
  simp only [Prog.eval, fProg, Prog.run_seq, Prog.run_set, Expr.val, Function.update_self]
  exact cfProg_4 CP FP k u l

theorem hProg_eval (k u l : ℕ) : (hProg CP.prog FP.prog).eval [k, u, l] = bagH p k u l := by
  simp only [Prog.eval, hProg, hE, Prog.run_seq, Prog.run_set, Expr.val, Function.update_self]
  rw [cfProg_3, cfProg_4]; rfl

theorem topProg_eval (k u l : ℕ) : (topProg CP.prog FP.prog).eval [k, u, l] = bagTop p k u l := by
  simp only [Prog.eval, topProg, hE, Prog.run_seq, Prog.run_set, Expr.val, Function.update_self]
  rw [cfProg_3, cfProg_4]; rfl

theorem mProg_eval (k t l : ℕ) : (mProg CP.prog FP.prog).eval [k, t, l] = bagM p k t l := by
  rw [Prog.eval]
  simp [mProg, mArgs, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val,
    Store.ofList, topProg_eval, fProg_eval, bagM]

theorem stepProg_eval (k v j b a : ℕ) :
    (stepProg CP.prog FP.prog).eval [k, v, j, b, a] = aStep p k v j b a := by
  rw [Prog.eval]
  simp [stepProg, aE, args3, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, Store.ofList,
    mProg_eval, fProg_eval, hProg_eval, aStep]

/-! **`bagA`** -/

/-- Before pass `j` down the ancestors of `(l, x)`. -/
def AInv (p : Params) (k t l x j : ℕ) (s : Store) : Prop :=
  s 0 = k ∧ s 1 = t ∧ s 2 = l ∧ s 3 = x ∧ s 4 = j ∧ s 5 = 2 ^ (l - j) ∧
    s 6 = bagA p k (t - (l - j)) j (x / 2 ^ (l - j))

theorem pow_div_two {m : ℕ} (h : 0 < m) : 2 ^ m / 2 = 2 ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ, Nat.mul_div_cancel _ (by norm_num), Nat.add_sub_cancel]

/-- The recurrence for `bagA` read downwards. -/
theorem bagA_down {k t l x j : ℕ} (hj : j < l) :
    aStep p k (t - (l - j)) j (x / 2 ^ (l - (j + 1)) % 2)
        (bagA p k (t - (l - j)) j (x / 2 ^ (l - j))) =
      bagA p k (t - (l - (j + 1))) (j + 1) (x / 2 ^ (l - (j + 1))) := by
  rw [bagA_succ, Nat.div_div_eq_div_mul, ← pow_succ, show t - (l - (j + 1)) - 1 = t - (l - j) by omega,
    show l - (j + 1) + 1 = l - j by omega]

theorem aBody_inv {k t l x j : ℕ} (hj : j < l) {s : Store} (h : AInv p k t l x j s) :
    AInv p k t l x (j + 1) ((aBody CP.prog FP.prog).run s).1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have hp : s 5 / 2 = 2 ^ (l - (j + 1)) := by rw [h5, pow_div_two (by omega)]; congr 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [aBody, Prog.run_seq, Prog.run_set, Prog.run_call', h0]
  · simp [aBody, Prog.run_seq, Prog.run_set, Prog.run_call', h1]
  · simp [aBody, Prog.run_seq, Prog.run_set, Prog.run_call', h2]
  · simp [aBody, Prog.run_seq, Prog.run_set, Prog.run_call', h3]
  · simp [aBody, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, h4]
  · simp [aBody, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, hp]
  · rw [← bagA_down hj, ← h6]
    simp [aBody, vE, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val,
      h0, h1, h2, h3, h4, h6, hp, stepProg_eval]

theorem dbl_inv {k t l x j : ℕ} {s : Store}
    (h : s 0 = k ∧ s 1 = t ∧ s 2 = l ∧ s 3 = x ∧ s 4 = 0 ∧ s 5 = 2 ^ j) :
    let s' := (dblBody.run s).1
    s' 0 = k ∧ s' 1 = t ∧ s' 2 = l ∧ s' 3 = x ∧ s' 4 = 0 ∧ s' 5 = 2 ^ (j + 1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  simp [dblBody, Prog.run_set, Expr.val, h0, h1, h2, h3, h4, h5, pow_succ, Nat.mul_two]

/-- The store after the doubling loop. -/
theorem dbl_loop (k t l x : ℕ) :
    let s := ((Prog.loop (.reg 2) dblBody).run ((Prog.set 5 (.lit 1)).run (Store.ofList [k, t, l, x])).1).1
    s 0 = k ∧ s 1 = t ∧ s 2 = l ∧ s 3 = x ∧ s 4 = 0 ∧ s 5 = 2 ^ l := by
  have hl := loop_inv (.reg 2) dblBody
    (fun j s ↦ s 0 = k ∧ s 1 = t ∧ s 2 = l ∧ s 3 = x ∧ s 4 = 0 ∧ s 5 = 2 ^ j)
    ((Prog.set 5 (.lit 1)).run (Store.ofList [k, t, l, x])).1 (fun _ _ _ h ↦ dbl_inv h)
    (by simp [Prog.run_set, Expr.val, Store.ofList])
  have hv : Expr.val ((Prog.set 5 (.lit 1)).run (Store.ofList [k, t, l, x])).1 (.reg 2) = l := by
    simp [Prog.run_set, Expr.val, Store.ofList]
  rw [hv] at hl
  exact hl

/-- The call for the root's `A` starts the invariant. -/
theorem aProg_init {k t l x : ℕ} {s : Store}
    (h : s 0 = k ∧ s 1 = t ∧ s 2 = l ∧ s 3 = x ∧ s 4 = 0 ∧ s 5 = 2 ^ l) :
    AInv p k t l x 0 ((Prog.call (fProg CP.prog FP.prog)
      [.reg 0, .sub (.sub (.reg 1) (.reg 2)) (.lit 1), .lit 1] 6).run s).1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Prog.run_call', Expr.val, h0, h1, h2, h3, h4, h5, fProg_eval, bagA_zero]

theorem aProg_eval (k t l x : ℕ) : (aProg CP.prog FP.prog).eval [k, t, l, x] = bagA p k t l x := by
  have h0 := aProg_init CP FP (dbl_loop k t l x)
  set s := ((Prog.call (fProg CP.prog FP.prog)
      [.reg 0, .sub (.sub (.reg 1) (.reg 2)) (.lit 1), .lit 1] 6).run
        ((Prog.loop (.reg 2) dblBody).run ((Prog.set 5 (.lit 1)).run
          (Store.ofList [k, t, l, x])).1).1).1 with hs
  have hl := loop_inv (.reg 2) (aBody CP.prog FP.prog) (AInv p k t l x) s
    (fun j hj _ h ↦ aBody_inv CP FP (by rw [Expr.val, h0.2.2.1] at hj; exact hj) h) h0
  rw [show Expr.val s (.reg 2) = l from h0.2.2.1] at hl
  have e : (aProg CP.prog FP.prog).eval [k, t, l, x] = ((Prog.loop (.reg 2) (aBody CP.prog FP.prog)).run s).1 6 := by
    simp only [Prog.eval, aProg, Prog.run_seq, Prog.run_set, Expr.val, Function.update_self, hs]
  rw [e, hl.2.2.2.2.2.2]
  simp

/-! **`bagN`** -/

/-- Before pass `j` up from level `k`. -/
def NInv (p : Params) (k t l j : ℕ) (s : Store) : Prop :=
  s 0 = k ∧ s 1 = t ∧ s 2 = l ∧ s 3 = k - j ∧ s 4 = bagN p k t (k + 1 - j)

theorem nBody_inv {k t l j : ℕ} (hj : j < k + 1 - l) {s : Store} (h : NInv p k t l j s) :
    NInv p k t l (j + 1) ((nBody CP.prog).run s).1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have e := bagN_of_le p k (t := t) (l := k - j) (by omega)
  rw [show k - j + 1 = k + 1 - j by omega] at e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [nBody, Prog.run_seq, Prog.run_set, Prog.run_call', h0]
  · simp [nBody, Prog.run_seq, Prog.run_set, Prog.run_call', h1]
  · simp [nBody, Prog.run_seq, Prog.run_set, Prog.run_call', h2]
  · simp [nBody, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, h3]; omega
  · rw [show k + 1 - (j + 1) = k - j by omega, e]
    simp [nBody, Prog.run_seq, Prog.run_set, Prog.run_call', Expr.val, h0, h1, h3, h4, CP.eval_eq]

theorem nProg_eval (k t l : ℕ) : (nProg CP.prog).eval [k, t, l] = bagN p k t l := by
  set s := ((Prog.set 3 (.reg 0)).run (Store.ofList [k, t, l])).1 with hs
  have h0 : NInv p k t l 0 s := by
    simp [hs, NInv, Prog.run_set, Expr.val, Store.ofList, bagN_of_lt p k (show k < k + 1 by omega)]
  have hv : Expr.val s (.sub (.add (.reg 0) (.lit 1)) (.reg 2)) = k + 1 - l := by
    simp [Expr.val, h0.1, h0.2.2.1]
  have hl := loop_inv _ (nBody CP.prog) (NInv p k t l) s
    (fun j hj _ h ↦ nBody_inv CP (by rw [hv] at hj; exact hj) h) h0
  rw [hv] at hl
  have e : (nProg CP.prog).eval [k, t, l] =
      ((Prog.loop (.sub (.add (.reg 0) (.lit 1)) (.reg 2)) (nBody CP.prog)).run s).1 4 := by
    simp only [Prog.eval, nProg, Prog.run_seq, Prog.run_set, Expr.val, Function.update_self, hs]
  rw [e, hl.2.2.2.2]
  by_cases hlk : l ≤ k + 1
  · rw [show k + 1 - (k + 1 - l) = l by omega]
  · rw [bagN_of_lt p k (show k < k + 1 - (k + 1 - l) by omega), bagN_of_lt p k (by omega)]

end BagPlace

end Uniform

end
