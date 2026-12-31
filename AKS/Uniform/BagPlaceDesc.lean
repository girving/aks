module
/-
  # The Bag Placement Oracle: Values of the Descent

  `placeBody_rel`: one pass of `placeBody` is one `descStep`, for stores related to descent
  states by `DRel` (registers `3, 4, 5, 6` hold `cl, cx, st, done`). So `placeCore` computes
  `descend` (`placeCore_rel`), and `placeLevelProg_eval`, `placeIdxProg_eval`,
  `placeRankProg_eval` give the three components of `placeSpec`.
-/

public import AKS.Uniform.BagPlaceValue

@[expose] public section

namespace Uniform

namespace BagPlace

variable {p : Params} (CP : CardProg p) (FP : FringeProg p)

/-- A store holding the inputs `k, t, w` and the descent state `d`. -/
def DRel (k t w : ℕ) (s : Store) (d : DState) : Prop :=
  s 0 = k ∧ s 1 = t ∧ s 2 = w ∧ s 3 = d.cl ∧ s 4 = d.cx ∧ s 5 = d.st ∧
    s 6 = if d.done then 1 else 0

theorem ownProg_run {k t cl cx : ℕ} {s : Store} (h0 : s 0 = k) (h1 : s 1 = t) (h3 : s 3 = cl)
    (h4 : s 4 = cx) :
    let s' := ((ownProg CP.prog FP.prog).run s).1
    (∀ i, i ≠ 8 → i ≠ 9 → i ≠ 10 → s' i = s i) ∧
      s' 9 = (if bagCard p k t cl = 0 then 0 else bagA p k t cl cx) ∧
      s' 10 = (if bagCard p k t cl = 0 then 0 else bagM p k t cl) := by
  by_cases hc : bagCard p k t cl = 0
  · refine ⟨fun i h8 h9 h10 ↦ ?_, ?_, ?_⟩
    · simp [ownProg, Prog.run_seq, Prog.run_call', Prog.run_ite, Prog.run_set, Expr.val, h0, h1,
        h3, cardGProg_eval, hc, h8, h9, h10]
    · simp [ownProg, Prog.run_seq, Prog.run_call', Prog.run_ite, Prog.run_set, Expr.val, h0, h1,
        h3, cardGProg_eval, hc]
    · simp [ownProg, Prog.run_seq, Prog.run_call', Prog.run_ite, Prog.run_set, Expr.val, h0, h1,
        h3, cardGProg_eval, hc]
  · refine ⟨fun i h8 h9 h10 ↦ ?_, ?_, ?_⟩
    · simp [ownProg, Prog.run_seq, Prog.run_call', Prog.run_ite, Expr.val, h0, h1, h3,
        cardGProg_eval, hc, h8, h9, h10]
    · simp [ownProg, Prog.run_seq, Prog.run_call', Prog.run_ite, Expr.val, h0, h1, h3, h4,
        cardGProg_eval, aProg_eval, hc]
    · simp [ownProg, Prog.run_seq, Prog.run_call', Prog.run_ite, Expr.val, h0, h1, h3,
        cardGProg_eval, mProg_eval, hc]

theorem moveP_rel {k t w L a m : ℕ} {d : DState} (hd : d.done = false) {s : Store}
    (h : DRel k t w s d) (h7 : s 7 = L) (h9 : s 9 = a) (h10 : s 10 = m) :
    DRel k t w (moveP.run s).1 (descMove w L a m d) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  by_cases c1 : w - d.st < a
  · simp [DRel, moveP, Prog.run_seq, Prog.run_set, Prog.run_ite, Expr.val, descMove, h0, h1, h2,
      h3, h4, h5, h9, c1]
  by_cases c2 : w - d.st < a + L
  · simp [DRel, moveP, leftP, Prog.run_seq, Prog.run_set, Prog.run_ite, Expr.val, descMove, h0,
      h1, h2, h3, h4, h5, h6, hd, h7, h9, c1, c2]
  by_cases c3 : w - d.st < a + L + m
  · simp [DRel, moveP, midP, Prog.run_seq, Prog.run_set, Prog.run_ite, Expr.val, descMove, h0,
      h1, h2, h3, h4, h5, h7, h9, h10, c1, c2, c3]
  by_cases c4 : w - d.st < a + 2 * L + m
  · simp [DRel, moveP, rightP, Prog.run_seq, Prog.run_set, Prog.run_ite, Expr.val, descMove, h0,
      h1, h2, h3, h4, h5, h6, hd, h7, h9, h10, c1, c2, c3, c4]
  · simp [DRel, moveP, topP, Prog.run_seq, Prog.run_set, Prog.run_ite, Expr.val, descMove, h0,
      h1, h2, h3, h4, h5, h7, h9, h10, c1, c2, c3, c4]

theorem placeBody_rel {k t w : ℕ} {d : DState} {s : Store} (h : DRel k t w s d) :
    DRel k t w ((placeBody CP.prog FP.prog).run s).1 (descStep p k t w d) := by
  cases hd : d.done
  · have h6 : s 6 = 0 := by rw [h.2.2.2.2.2.2, hd]; rfl
    set s₁ := ((Prog.call (nProg CP.prog) [.reg 0, .reg 1, .add (.reg 3) (.lit 1)] 7).run s).1
      with hs₁
    have g : ∀ i, i ≠ 7 → s₁ i = s i := fun i hi ↦ by simp [hs₁, Prog.run_call', hi]
    have g7 : s₁ 7 = bagN p k t (d.cl + 1) := by
      simp [hs₁, Prog.run_call', Expr.val, h.1, h.2.1, h.2.2.2.1, nProg_eval]
    have h₁ : DRel k t w s₁ d := by
      obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨by rw [g 0 (by omega), h0], by rw [g 1 (by omega), h1], by rw [g 2 (by omega), h2],
        by rw [g 3 (by omega), h3], by rw [g 4 (by omega), h4], by rw [g 5 (by omega), h5],
        by rw [g 6 (by omega), h6]⟩
    have e : ((placeBody CP.prog FP.prog).run s).1 = ((Prog.ite (.eq (.reg 7) (.lit 0))
        (.set 6 (.lit 1)) (.seq (ownProg CP.prog FP.prog) moveP)).run s₁).1 := by
      simp only [placeBody, Prog.run_ite, Expr.val, h6, ne_eq, not_true_eq_false, ↓reduceIte,
        Prog.run_seq, hs₁]
    rw [e]
    by_cases hL : bagN p k t (d.cl + 1) = 0
    · obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := h₁
      simp [DRel, descStep, hd, hL, Prog.run_ite, Prog.run_set, Expr.val, g7, h0, h1, h2, h3, h4, h5]
    · obtain ⟨o, o9, o10⟩ := ownProg_run CP FP h₁.1 h₁.2.1 h₁.2.2.2.1 h₁.2.2.2.2.1
      have h₂ : DRel k t w ((ownProg CP.prog FP.prog).run s₁).1 d := by
        obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h₁
        exact ⟨by rw [o 0 (by omega) (by omega) (by omega), h0],
          by rw [o 1 (by omega) (by omega) (by omega), h1],
          by rw [o 2 (by omega) (by omega) (by omega), h2],
          by rw [o 3 (by omega) (by omega) (by omega), h3],
          by rw [o 4 (by omega) (by omega) (by omega), h4],
          by rw [o 5 (by omega) (by omega) (by omega), h5],
          by rw [o 6 (by omega) (by omega) (by omega), h6]⟩
      have m := moveP_rel hd h₂ (by rw [o 7 (by omega) (by omega) (by omega), g7]) o9 o10
      have e2 : descStep p k t w d = descMove w (bagN p k t (d.cl + 1))
          (if bagCard p k t d.cl = 0 then 0 else bagA p k t d.cl d.cx)
          (if bagCard p k t d.cl = 0 then 0 else bagM p k t d.cl) d := by
        simp [descStep, hd, hL]
      rw [e2]
      simpa [Prog.run_ite, Prog.run_seq, Expr.val, g7, hL] using m
  · have h6 : s 6 = 1 := by rw [h.2.2.2.2.2.2, hd]; rfl
    have e : descStep p k t w d = d := by simp [descStep, hd]
    rw [e]
    simpa [placeBody, Prog.run_ite, Expr.val, h6, Prog.run] using h

theorem placeCore_rel (k t w : ℕ) :
    DRel k t w ((placeCore CP.prog FP.prog).run (Store.ofList [k, t, w])).1 (descend p k t w) := by
  have hl := loop_inv (.add (.reg 0) (.lit 1)) (placeBody CP.prog FP.prog)
    (fun j s ↦ DRel k t w s ((descStep p k t w)^[j] DState.init)) (Store.ofList [k, t, w])
    (fun j _ s' h ↦ by
      rw [Function.iterate_succ_apply']; exact placeBody_rel CP FP h)
    (by simp [DRel, Store.ofList, DState.init])
  have hv : Expr.val (Store.ofList [k, t, w]) (.add (.reg 0) (.lit 1)) = k + 1 := by
    simp [Expr.val, Store.ofList]
  rw [hv] at hl
  exact hl

theorem placeLevelProg_eval (k t w : ℕ) :
    (placeLevelProg CP.prog FP.prog).eval [k, t, w] = (placeSpec p k t w).1 := by
  simp only [Prog.eval, placeLevelProg, Prog.run_seq, Prog.run_set, Expr.val, Function.update_self]
  exact (placeCore_rel CP FP k t w).2.2.2.1

theorem placeIdxProg_eval (k t w : ℕ) :
    (placeIdxProg CP.prog FP.prog).eval [k, t, w] = (placeSpec p k t w).2.1 := by
  simp only [Prog.eval, placeIdxProg, Prog.run_seq, Prog.run_set, Expr.val, Function.update_self]
  exact (placeCore_rel CP FP k t w).2.2.2.2.1

theorem placeRankProg_eval (k t w : ℕ) :
    (placeRankProg CP.prog FP.prog).eval [k, t, w] = (placeSpec p k t w).2.2 := by
  simp only [Prog.eval, placeRankProg, Prog.run_seq, Prog.run_set, Expr.val, Function.update_self]
  have h := placeCore_rel CP FP k t w
  rw [h.2.2.1, h.2.2.2.2.2.1]; rfl

end BagPlace

end Uniform

end
