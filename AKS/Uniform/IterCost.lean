module
/-
  # The Cost of the Iterated Network's Programs

  `iterPartner_cost_le`: the partner program costs the count program, `T` search steps (each a
  call of the stage-depth program plus linear operations on the layer left, the depth and the
  stage), and one call of the stage-partner program. `iterDepth_cost_le`: the count program and
  `T` steps, each a stage-depth call and two additions.
-/

public import AKS.Uniform.IterProg

@[expose] public section

namespace Uniform

open Prog

theorem iterBody_cost (k : ℕ) (D : Prog) (e : List ℕ) (σ : Store) (hσ : (List.range k).map σ = e) :
    ((iterBody k D).run σ).2 ≤ D.cost (e ++ [σ (k + 3)]) +
      2 * ((σ (k + 1)).size + (D.eval (e ++ [σ (k + 3)])).size + (σ (k + 3)).size) + k + 30 := by
  have hD : (regs (List.range k ++ [k + 3])).map (·.val σ) = e ++ [σ (k + 3)] := by
    rw [regs_val, List.map_append, hσ]; rfl
  have hc : ((regs (List.range k ++ [k + 3])).map (·.cost σ)).sum = k + 1 := by simp
  set d := D.eval (e ++ [σ (k + 3)])
  have hsk : ∀ σ', Prog.skip.run σ' = (σ', 1) := fun _ ↦ rfl
  simp only [iterBody, run_seq, run_call', hD, hc, run_ite, run_set]
  by_cases hf : σ (k + 4) ≠ 0
  · simp [hf, Expr.val, Expr.cost, Expr.linCost, hsk]
    omega
  · simp only [ne_eq, not_not] at hf
    by_cases hl : σ (k + 1) < d
    · simp [hf, hl, Expr.val, Expr.cost, Expr.linCost, d]
      omega
    · simp [hf, hl, Expr.val, Expr.cost, Expr.linCost, d]
      omega

theorem iterDepthBody_cost (k : ℕ) (D : Prog) (e : List ℕ) (σ : Store)
    (hσ : (List.range k).map σ = e) :
    ((iterDepthBody k D).run σ).2 ≤ D.cost (e ++ [σ (k + 1)]) + (σ (k + 2)).size +
      (D.eval (e ++ [σ (k + 1)])).size + (σ (k + 1)).size + k + 20 := by
  have hD : (regs (List.range k ++ [k + 1])).map (·.val σ) = e ++ [σ (k + 1)] := by
    rw [regs_val, List.map_append, hσ]; rfl
  have hc : ((regs (List.range k ++ [k + 1])).map (·.cost σ)).sum = k + 1 := by simp
  simp only [iterDepthBody, run_seq, run_call', hD, hc, run_set]
  simp [Expr.val, Expr.cost, Expr.linCost]
  omega

/-- The partner program's cost, from bounds on the stage programs at the stages searched. -/
theorem iterPartner_cost_le (k : ℕ) (TP D P : Prog) (e : List ℕ) (he : e.length = k) (w τ cD cP : ℕ)
    (hD : ∀ s < TP.eval e, D.cost (e ++ [s]) + 2 * (D.eval (e ++ [s])).size ≤ cD)
    (hP : ∀ s < TP.eval e, ∀ r ≤ τ, P.cost (e ++ [s, w, r]) ≤ cP) :
    (iterPartner k TP D P).cost (e ++ [w, τ]) ≤ TP.cost e +
      TP.eval e * (cD + 2 * (τ.size + (TP.eval e).size) + k + 31) + cP + (TP.eval e).size + 3 * k + 24 := by
  subst he
  set T := TP.eval e
  set σ0 := Store.ofList (e ++ [w, τ])
  have h0 : (List.range e.length).map σ0 = e := by rw [map_range_ofList _ _ (by simp)]; simp
  set σ1 := Function.update σ0 (e.length + 2) T
  have h1 : (List.range e.length).map σ1 = e := by rw [map_range_update _ _ _ _ (by omega), h0]
  have hs1 : srch e.length σ1 = (0, τ, 0) := by
    simp only [srch, σ1, Function.update_apply]
    simp [σ0, ofList_ge, Store.ofList]
  have hT : (Expr.reg (e.length + 2)).val σ1 = T := by simp [Expr.val, σ1]
  have hstep : ∀ j ≤ T, (List.range e.length).map ((iterF e.length D)^[j] σ1) = e ∧
      srch e.length ((iterF e.length D)^[j] σ1) = (locStep fun s ↦ D.eval (e ++ [s]))^[j] (0, τ, 0) := by
    intro j _
    obtain ⟨g1, g2⟩ := iterF_iterate e.length D e σ1 h1 j
    exact ⟨by rw [map_range_congr fun i hi ↦ g1 i (by omega), h1], by rw [g2, hs1]⟩
  have hloop := Prog.iter_cost_le_of (iterBody e.length D).run (iterF e.length D) (fun _ ↦ rfl)
    (cD + 2 * (τ.size + T.size) + e.length + 30) T σ1 fun j hj ↦ by
      obtain ⟨g1, g2⟩ := hstep j hj.le
      obtain ⟨i1, i2, -⟩ := locStep_iterate_inv (fun s ↦ D.eval (e ++ [s])) τ j
      rw [← g2] at i1 i2
      simp only [srch] at i1 i2
      have hb := iterBody_cost e.length D e _ g1
      rw [i1] at hb
      have := hD j hj
      have := Nat.size_le_size i2
      have := Nat.size_le_size hj.le
      omega
  obtain ⟨g1, g2⟩ := hstep T le_rfl
  have hwT : ((iterF e.length D)^[T] σ1) e.length = w := by
    rw [(iterF_iterate e.length D e σ1 h1 T).1 _ (by omega)]
    simp [σ1, σ0, Store.ofList]
  obtain ⟨-, i2, i3⟩ := locStep_iterate_inv (fun s ↦ D.eval (e ++ [s])) τ T
  rw [← g2] at i2 i3
  simp only [srch] at i2 i3
  set σT := (iterF e.length D)^[T] σ1
  have hfin : ((Prog.ite (.reg (e.length + 4))
        (.seq (.set (e.length + 3) (.sub (.reg (e.length + 4)) (.lit 1)))
          (.call P (regs (List.range e.length ++ [e.length + 3, e.length, e.length + 1])) 0))
        (.set 0 (.lit 0))).run σT).2 ≤ cP + T.size + 2 * e.length + 20 := by
    rw [run_ite]
    by_cases hx : σT (e.length + 4) ≠ 0
    · have hc : (Expr.reg (e.length + 4)).val σT ≠ 0 := hx
      simp only [hc, ne_eq, not_false_eq_true, ite_true, run_seq, run_set, run_call', regs_val]
      have hargs : (List.range e.length ++ [e.length + 3, e.length, e.length + 1]).map
          (Function.update σT (e.length + 3) ((Expr.reg (e.length + 4)).sub (.lit 1) |>.val σT)) =
          e ++ [σT (e.length + 4) - 1, σT e.length, σT (e.length + 1)] := by
        rw [List.map_append, map_range_congr fun j hj ↦ Function.update_of_ne (by omega) _ _, g1]
        simp [Expr.val]
      rw [hargs, hwT]
      have := hP (σT (e.length + 4) - 1) (by omega) _ i2
      have := Nat.size_le_size i3
      simp [Expr.cost, Expr.linCost, Expr.val]
      omega
    · have hc : (Expr.reg (e.length + 4)).val σT = 0 := by simp only [Expr.val]; omega
      simp only [hc, ne_eq, not_true_eq_false, ite_false, run_set]
      simp [Expr.cost]
  show ((iterPartner e.length TP D P).run σ0).2 ≤ _
  rw [iterPartner, run_seq, run_seq, run_loop, run_call', regs_val, h0, hT, regs_cost, List.length_range]
  dsimp only
  rw [Prog.iter_fst _ (iterF e.length D) fun _ ↦ rfl, show TP.eval e = T from rfl,
    show Function.update σ0 (e.length + 2) T = σ1 from rfl, show (iterF e.length D)^[T] σ1 = σT from rfl]
  have hm : T * (cD + 2 * (τ.size + T.size) + e.length + 30 + 1) =
      T * (cD + 2 * (τ.size + T.size) + e.length + 31) := by ring_nf
  simp only [Expr.cost]
  omega

/-- The depth program's cost, from bounds on the stage-depth program and on the total depth. -/
theorem iterDepth_cost_le (k : ℕ) (TP D : Prog) (e : List ℕ) (he : e.length = k) (cD A : ℕ)
    (hD : ∀ s < TP.eval e, D.cost (e ++ [s]) + (D.eval (e ++ [s])).size ≤ cD)
    (hA : (((List.range (TP.eval e)).map fun s ↦ D.eval (e ++ [s])).sum).size ≤ A) :
    (iterDepth k TP D).cost e ≤ TP.cost e +
      TP.eval e * (cD + A + (TP.eval e).size + k + 21) + k + 10 := by
  subst he
  set T := TP.eval e
  set σ1 := Function.update (Store.ofList e) e.length T
  have h0 : (List.range e.length).map (Store.ofList e) = e := by
    rw [map_range_ofList _ _ le_rfl]; simp
  have h1 : (List.range e.length).map σ1 = e := by rw [map_range_update _ _ _ _ le_rfl, h0]
  have hT : (Expr.reg e.length).val σ1 = T := by simp [Expr.val, σ1]
  have hloop := Prog.iter_cost_le_of (iterDepthBody e.length D).run
    (fun s ↦ ((iterDepthBody e.length D).run s).1) (fun _ ↦ rfl)
    (cD + A + T.size + e.length + 20) T σ1 fun j hj ↦ by
      obtain ⟨g1, g2, g3⟩ := iterDepthBody_iterate e.length D e σ1 h1 (by simp [σ1, ofList_ge])
        (by simp [σ1, ofList_ge]) j
      have hb := iterDepthBody_cost e.length D e _ (by rw [map_range_congr g1, h1])
      rw [g2, g3] at hb
      have hsum : ((List.range j).map fun s ↦ D.eval (e ++ [s])).sum ≤
          ((List.range T).map fun s ↦ D.eval (e ++ [s])).sum := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj.le
        rw [hm, List.range_add, List.map_append, List.sum_append]
        omega
      have := Nat.size_le_size hsum
      have := hD j hj
      have := Nat.size_le_size hj.le
      omega
  show ((iterDepth e.length TP D).run (Store.ofList e)).2 ≤ _
  rw [iterDepth, run_seq, run_seq, run_loop, run_call', regs_val, h0, hT, regs_cost, List.length_range]
  rw [show TP.eval e = T from rfl, show Function.update (Store.ofList e) e.length T = σ1 from rfl]
  have hm : T * (cD + A + T.size + e.length + 20 + 1) = T * (cD + A + T.size + e.length + 21) := by
    ring_nf
  simp only [run_set, Expr.cost]
  omega

end Uniform

end
