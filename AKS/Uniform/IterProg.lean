module
/-
  # Programs for Iterated Networks

  For `k` parameter registers `e`, a stage-count program `TP` (the count `T` on `e`), a
  stage-depth program `D` and a stage-partner program `P` (both on `e ++ [s]`, then `w, τ`):

  - `iterPartner k TP D P` on `e ++ [w, τ]` runs the stage search `locStep` for `T` steps
    (`iterBody`), keeping the stage in register `k + 3`, the layer left in `k + 1` and the found
    flag in `k + 4`, then asks `P` at the stage found (`iterPartner_eval`).
  - `iterDepth k TP D` on `e` sums the `T` stage depths (`iterDepth_eval`).
-/

public import AKS.Uniform.Iter
public import AKS.Uniform.Fuel

@[expose] public section

namespace Uniform

open Prog

/-- One step of the stage search: the depth of stage `r (k + 3)` into `k + 5`, then `locStep`. -/
def iterBody (k : ℕ) (D : Prog) : Prog :=
  .seq (.call D (regs (List.range k ++ [k + 3])) (k + 5))
    (.seq (.ite (.reg (k + 4)) .skip
        (.ite (.lt (.reg (k + 1)) (.reg (k + 5))) (.set (k + 4) (.add (.reg (k + 3)) (.lit 1)))
          (.set (k + 1) (.sub (.reg (k + 1)) (.reg (k + 5))))))
      (.set (k + 3) (.add (.reg (k + 3)) (.lit 1))))

/-- The partner program of the iterated network. -/
def iterPartner (k : ℕ) (TP D P : Prog) : Prog :=
  .seq (.call TP (regs (List.range k)) (k + 2))
    (.seq (.loop (.reg (k + 2)) (iterBody k D))
      (.ite (.reg (k + 4))
        (.seq (.set (k + 3) (.sub (.reg (k + 4)) (.lit 1)))
          (.call P (regs (List.range k ++ [k + 3, k, k + 1])) 0))
        (.set 0 (.lit 0))))

/-- One step of the depth sum: stage `r (k + 1)`'s depth added to `r (k + 2)`. -/
def iterDepthBody (k : ℕ) (D : Prog) : Prog :=
  .seq (.call D (regs (List.range k ++ [k + 1])) (k + 3))
    (.seq (.set (k + 2) (.add (.reg (k + 2)) (.reg (k + 3))))
      (.set (k + 1) (.add (.reg (k + 1)) (.lit 1))))

/-- The depth program of the iterated network. -/
def iterDepth (k : ℕ) (TP D : Prog) : Prog :=
  .seq (.call TP (regs (List.range k)) k)
    (.seq (.loop (.reg k) (iterDepthBody k D)) (.set 0 (.reg (k + 2))))

/-! **Store facts** -/

theorem ofList_ge {xs : List ℕ} {j : ℕ} (h : xs.length ≤ j) : Store.ofList xs j = 0 := by
  simp [Store.ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem ofList_append_lt {e xs : List ℕ} {j : ℕ} (h : j < e.length) :
    Store.ofList (e ++ xs) j = e[j] := by
  simp [Store.ofList, List.getD_eq_getElem?_getD, List.getElem?_append_left h,
    List.getElem?_eq_getElem h]

theorem map_range_congr {k : ℕ} {σ σ' : Store} (h : ∀ j < k, σ' j = σ j) :
    (List.range k).map σ' = (List.range k).map σ :=
  List.map_congr_left fun j hj ↦ h j (List.mem_range.mp hj)

/-! **The stage search** -/

/-- The search state of a store. -/
def srch (k : ℕ) (σ : Store) : ℕ × ℕ × ℕ := (σ (k + 3), σ (k + 1), σ (k + 4))

theorem iterBody_run (k : ℕ) (D : Prog) (e : List ℕ) (σ : Store) (hσ : (List.range k).map σ = e) :
    (∀ j < k + 1, ((iterBody k D).run σ).1 j = σ j) ∧
      srch k ((iterBody k D).run σ).1 = locStep (fun s ↦ D.eval (e ++ [s])) (srch k σ) := by
  have hD : (regs (List.range k ++ [k + 3])).map (·.val σ) = e ++ [σ (k + 3)] := by
    rw [regs_val, List.map_append, hσ]; rfl
  set d := D.eval (e ++ [σ (k + 3)])
  have hrun : ((iterBody k D).run σ).1 = Function.update ((if σ (k + 4) ≠ 0 then
      Function.update σ (k + 5) d
      else if σ (k + 1) < d then Function.update (Function.update σ (k + 5) d) (k + 4) (σ (k + 3) + 1)
      else Function.update (Function.update σ (k + 5) d) (k + 1) (σ (k + 1) - d)))
      (k + 3) (σ (k + 3) + 1) := by
    simp only [iterBody, run_seq, run_call', hD, run_ite, run_set]
    have hsk : Prog.skip.run (Function.update σ (k + 5) d) = (Function.update σ (k + 5) d, 1) := rfl
    by_cases hf : σ (k + 4) ≠ 0
    · simp [hf, Expr.val, d, hsk]
    · by_cases hl : σ (k + 1) < d
      · simp [hf, hl, Expr.val, d]
      · simp [hf, hl, Expr.val, d]
  rw [hrun]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]
    split_ifs
    · rw [Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · by_cases hf : σ (k + 4) ≠ 0
    · simp [hf, srch, locStep]
    · simp only [ne_eq, not_not] at hf
      by_cases hl : σ (k + 1) < d
      · simp [hf, hl, srch, locStep, d]
      · simp [hf, hl, srch, locStep, d]

/-- The loop's store map. -/
def iterF (k : ℕ) (D : Prog) (σ : Store) : Store := ((iterBody k D).run σ).1

theorem iterF_iterate (k : ℕ) (D : Prog) (e : List ℕ) (σ : Store) (hσ : (List.range k).map σ = e) :
    ∀ m, (∀ j < k + 1, ((iterF k D)^[m] σ) j = σ j) ∧
      srch k ((iterF k D)^[m] σ) = (locStep fun s ↦ D.eval (e ++ [s]))^[m] (srch k σ)
  | 0 => ⟨fun _ _ ↦ rfl, rfl⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := iterF_iterate k D e σ hσ m
    have hm : (List.range k).map ((iterF k D)^[m] σ) = e := by
      rw [map_range_congr fun j hj ↦ h1 j (by omega), hσ]
    obtain ⟨g1, g2⟩ := iterBody_run k D e _ hm
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h2]
    exact ⟨fun j hj ↦ (g1 j hj).trans (h1 j hj), g2⟩

/-- The search depends only on the depths of the stages it passes. -/
theorem locStep_iterate_congr {D D' : ℕ → ℕ} (τ : ℕ) :
    ∀ m, (∀ s < m, D s = D' s) → (locStep D)^[m] (0, τ, 0) = (locStep D')^[m] (0, τ, 0)
  | 0, _ => rfl
  | m + 1, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      locStep_iterate_congr τ m fun s hs ↦ h s (by omega)]
    have hs := (locStep_iterate_inv D' τ m).1
    generalize (locStep D')^[m] (0, τ, 0) = x at *
    obtain ⟨s, r, f⟩ := x
    simp only at hs
    simp only [locStep, h s (by omega)]

/-- The partner program's output from the final search state. -/
def iterOut (P : Prog) (e : List ℕ) (w : ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  if x.2.2 ≠ 0 then P.eval (e ++ [x.2.2 - 1, w, x.2.1]) else 0

/-- The partner program: the search state after `T` steps, then `P` at the stage found. -/
theorem iterPartner_eval (k : ℕ) (TP D P : Prog) (e : List ℕ) (he : e.length = k) (w τ : ℕ) :
    (iterPartner k TP D P).eval (e ++ [w, τ]) =
      iterOut P e w ((locStep fun s ↦ D.eval (e ++ [s]))^[TP.eval e] (0, τ, 0)) := by
  subst he
  set σ0 := Store.ofList (e ++ [w, τ])
  have h0 : (List.range e.length).map σ0 = e := by rw [map_range_ofList _ _ (by simp)]; simp
  set σ1 := Function.update σ0 (e.length + 2) (TP.eval e)
  have h1 : (List.range e.length).map σ1 = e := by rw [map_range_update _ _ _ _ (by omega), h0]
  have hs1 : srch e.length σ1 = (0, τ, 0) := by
    simp only [srch, σ1, Function.update_apply]
    simp [σ0, ofList_ge, Store.ofList]
  have hw : σ1 e.length = w := by simp [σ1, σ0, Store.ofList]
  have hT : (Expr.reg (e.length + 2)).val σ1 = TP.eval e := by simp [Expr.val, σ1]
  obtain ⟨g1, g2⟩ := iterF_iterate e.length D e σ1 h1 (TP.eval e)
  rw [hs1] at g2
  set σT := (iterF e.length D)^[TP.eval e] σ1
  have hσT : (List.range e.length).map σT = e := by
    rw [map_range_congr fun j hj ↦ g1 j (by omega), h1]
  have hwT : σT e.length = w := (g1 _ (by omega)).trans hw
  have hrun : ((iterPartner e.length TP D P).run σ0).1 =
      ((Prog.ite (.reg (e.length + 4))
        (.seq (.set (e.length + 3) (.sub (.reg (e.length + 4)) (.lit 1)))
          (.call P (regs (List.range e.length ++ [e.length + 3, e.length, e.length + 1])) 0))
        (.set 0 (.lit 0))).run σT).1 := by
    rw [iterPartner, run_seq, run_seq, run_loop, run_call', regs_val, h0, hT]
    rw [Prog.iter_fst _ (iterF e.length D) fun _ ↦ rfl]
  show ((iterPartner e.length TP D P).run σ0).1 0 = _
  rw [hrun]
  have hf : σT (e.length + 4) = ((locStep fun s ↦ D.eval (e ++ [s]))^[TP.eval e] (0, τ, 0)).2.2 := by
    rw [← g2]; rfl
  have hr : σT (e.length + 1) = ((locStep fun s ↦ D.eval (e ++ [s]))^[TP.eval e] (0, τ, 0)).2.1 := by
    rw [← g2]; rfl
  generalize (locStep fun s ↦ D.eval (e ++ [s]))^[TP.eval e] (0, τ, 0) = x at hf hr ⊢
  unfold iterOut
  rw [run_ite]
  by_cases hx : x.2.2 ≠ 0
  · rw [ite_eq_left hx]
    have hc : (Expr.reg (e.length + 4)).val σT ≠ 0 := by simp only [Expr.val, hf]; exact hx
    simp only [hc, ne_eq, not_false_eq_true, ite_true, run_seq, run_set, run_call', regs_val]
    rw [Function.update_self]
    congr 1
    rw [List.map_append, map_range_congr fun j hj ↦ Function.update_of_ne (by omega) _ _, hσT]
    simp [Expr.val, hf, hr, hwT]
  · rw [ite_eq_right hx]
    have hc : (Expr.reg (e.length + 4)).val σT = 0 := by simp only [Expr.val, hf]; omega
    simp only [hc, ne_eq, not_true_eq_false, ite_false, run_set, Function.update_self]
    rfl

/-! **The depth sum** -/

theorem iterDepthBody_run (k : ℕ) (D : Prog) (e : List ℕ) (σ : Store)
    (hσ : (List.range k).map σ = e) :
    (∀ j < k, ((iterDepthBody k D).run σ).1 j = σ j) ∧
      ((iterDepthBody k D).run σ).1 (k + 1) = σ (k + 1) + 1 ∧
      ((iterDepthBody k D).run σ).1 (k + 2) = σ (k + 2) + D.eval (e ++ [σ (k + 1)]) := by
  have hD : (regs (List.range k ++ [k + 1])).map (·.val σ) = e ++ [σ (k + 1)] := by
    rw [regs_val, List.map_append, hσ]; rfl
  simp only [iterDepthBody, run_seq, run_call', hD, run_set]
  refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  · simp [Expr.val]
  · simp [Expr.val]

theorem iterDepthBody_iterate (k : ℕ) (D : Prog) (e : List ℕ) (σ : Store)
    (hσ : (List.range k).map σ = e) (h1 : σ (k + 1) = 0) (h2 : σ (k + 2) = 0) :
    ∀ m, (∀ j < k, ((fun s ↦ ((iterDepthBody k D).run s).1)^[m] σ) j = σ j) ∧
      ((fun s ↦ ((iterDepthBody k D).run s).1)^[m] σ) (k + 1) = m ∧
      ((fun s ↦ ((iterDepthBody k D).run s).1)^[m] σ) (k + 2) =
        ((List.range m).map fun s ↦ D.eval (e ++ [s])).sum
  | 0 => ⟨fun _ _ ↦ rfl, h1, by simp [h2]⟩
  | m + 1 => by
    obtain ⟨g1, g2, g3⟩ := iterDepthBody_iterate k D e σ hσ h1 h2 m
    have hm : (List.range k).map ((fun s ↦ ((iterDepthBody k D).run s).1)^[m] σ) = e := by
      rw [map_range_congr g1, hσ]
    obtain ⟨f1, f2, f3⟩ := iterDepthBody_run k D e _ hm
    rw [Function.iterate_succ_apply']
    refine ⟨fun j hj ↦ (f1 j hj).trans (g1 j hj), by rw [f2, g2], ?_⟩
    rw [f3, g3, g2, List.range_succ, List.map_append, List.sum_append]
    simp

theorem iterDepth_eval (k : ℕ) (TP D : Prog) (e : List ℕ) (he : e.length = k) :
    (iterDepth k TP D).eval e = ((List.range (TP.eval e)).map fun s ↦ D.eval (e ++ [s])).sum := by
  subst he
  set σ1 := Function.update (Store.ofList e) e.length (TP.eval e)
  have h0 : (List.range e.length).map (Store.ofList e) = e := by
    rw [map_range_ofList _ _ le_rfl]; simp
  have h1 : (List.range e.length).map σ1 = e := by rw [map_range_update _ _ _ _ le_rfl, h0]
  have hrun : ((Prog.call TP (regs (List.range e.length)) e.length).run (Store.ofList e)).1 = σ1 := by
    rw [run_call', regs_val, h0]
  rw [iterDepth, eval_init_loop (fun _ ↦ rfl) (e.length + 2) hrun]
  have hT : (Expr.reg e.length).val σ1 = TP.eval e := by simp [Expr.val, σ1]
  rw [hT]
  exact (iterDepthBody_iterate e.length D e σ1 h1 (by simp [σ1, ofList_ge])
    (by simp [σ1, ofList_ge]) _).2.2

end Uniform

end
