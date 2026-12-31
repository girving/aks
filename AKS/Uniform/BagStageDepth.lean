module
/-
  # One Stage of the Bag Tree: the Depth Program

  The union over the bags runs every bag's separator for as many layers as the deepest one
  needs. Bags on one level have the same size and parameters (`selL`), so the depth is the
  maximum over the `k + 1` levels of the separator family's depth (`dmax`). `depthP G` on
  `[k, t, …]` computes it, given the inner family's depth program `G` (`depthP_eval`).
-/

public import AKS.Uniform.BagStageProgs

@[expose] public section

namespace Uniform

namespace BagStage

/-- The maximum of `f 0, …, f (n − 1)` (`0` for `n = 0`). -/
def dmax (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (dmax f n) (f n)

theorem le_dmax (f : ℕ → ℕ) {l n : ℕ} (h : l < n) : f l ≤ dmax f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- One level: its separator inputs into registers `4, 5, 6`, their depth into `7`, the running
    maximum in `3`, the level in `2`. -/
def depthBody (G : Prog) : Prog :=
  .seq (.call lvlParam [.reg 0, .reg 1, .reg 2, .lit 0] 4)
  (.seq (.call lvlParam [.reg 0, .reg 1, .reg 2, .lit 1] 5)
  (.seq (.call lvlParam [.reg 0, .reg 1, .reg 2, .lit 2] 6)
  (.seq (.call G [.reg 4, .reg 5, .reg 6] 7)
  (.seq (.ite (.lt (.reg 3) (.reg 7)) (.set 3 (.reg 7)) (.set 3 (.reg 3)))
    (.set 2 (.add (.reg 2) (.lit 1)))))))

/-- On `[k, t]`: the maximum over the levels `0 … k`. -/
def depthCore (G : Prog) : Prog :=
  .seq (.loop (.add (.reg 0) (.lit 1)) (depthBody G)) (.set 0 (.reg 3))

/-- On `[k, t, …]`: `depthCore` on `[k, t]`. -/
def depthP (G : Prog) : Prog := .call (depthCore G) [.reg 0, .reg 1] 0

/-- A level's separator depth, by `G`. -/
def lvlDepth (G : Prog) (k t l : ℕ) : ℕ := G.eval (selL k t l).enc

/-- The store after `j` levels. -/
def DInvS (G : Prog) (k t j : ℕ) (s : Store) : Prop :=
  s 0 = k ∧ s 1 = t ∧ s 2 = j ∧ s 3 = dmax (lvlDepth G k t) j

theorem depthBody_inv (G : Prog) {k t j : ℕ} {s : Store} (h : DInvS G k t j s) :
    DInvS G k t (j + 1) ((depthBody G).run s).1 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  set s₁ := ((Prog.call lvlParam [.reg 0, .reg 1, .reg 2, .lit 0] 4).run s).1 with hs₁
  set s₂ := ((Prog.call lvlParam [.reg 0, .reg 1, .reg 2, .lit 1] 5).run s₁).1 with hs₂
  set s₃ := ((Prog.call lvlParam [.reg 0, .reg 1, .reg 2, .lit 2] 6).run s₂).1 with hs₃
  set s₄ := ((Prog.call G [.reg 4, .reg 5, .reg 6] 7).run s₃).1 with hs₄
  have a1 : ∀ i, i ≠ 4 → s₁ i = s i := fun i hi ↦ call_fst_ne hi
  have a2 : ∀ i, i ≠ 5 → s₂ i = s₁ i := fun i hi ↦ call_fst_ne hi
  have a3 : ∀ i, i ≠ 6 → s₃ i = s₂ i := fun i hi ↦ call_fst_ne hi
  have a4 : ∀ i, i ≠ 7 → s₄ i = s₃ i := fun i hi ↦ call_fst_ne hi
  have e : ∀ i, i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 → s₄ i = s i := fun i b c d g ↦ by
    rw [a4 i g, a3 i d, a2 i c, a1 i b]
  have v4 : s₁ 4 = (selL k t j).m := by
    rw [hs₁, call_fst_self]
    simp only [List.map_cons, List.map_nil, Expr.val, h0, h1, h2]
    rw [lvlParam_eval _ _ _ _ (by norm_num)]; rfl
  have v5 : s₂ 5 = (selL k t j).a := by
    rw [hs₂, call_fst_self]
    simp only [List.map_cons, List.map_nil, Expr.val, a1 0 (by omega), a1 1 (by omega),
      a1 2 (by omega), h0, h1, h2]
    rw [lvlParam_eval _ _ _ _ (by norm_num)]; rfl
  have v6 : s₃ 6 = (selL k t j).b := by
    rw [hs₃, call_fst_self]
    simp only [List.map_cons, List.map_nil, Expr.val, a2 0 (by omega), a2 1 (by omega),
      a2 2 (by omega), a1 0 (by omega), a1 1 (by omega), a1 2 (by omega), h0, h1, h2]
    rw [lvlParam_eval _ _ _ _ (by norm_num)]; rfl
  have v7 : s₄ 7 = lvlDepth G k t j := by
    rw [hs₄, call_fst_self]
    simp only [List.map_cons, List.map_nil, Expr.val]
    rw [a3 4 (by omega), a3 5 (by omega), v6, a2 4 (by omega), v5, v4]
    rfl
  have hrun : ((depthBody G).run s).1 = ((Prog.set 2 (.add (.reg 2) (.lit 1))).run
      ((Prog.ite (.lt (.reg 3) (.reg 7)) (.set 3 (.reg 7)) (.set 3 (.reg 3))).run s₄).1).1 := rfl
  rw [hrun]
  have m3 : ((Prog.ite (.lt (.reg 3) (.reg 7)) (.set 3 (.reg 7)) (.set 3 (.reg 3))).run s₄).1 =
      Function.update s₄ 3 (max (s₄ 3) (s₄ 7)) := by
    rw [Prog.run_ite]
    by_cases c : s₄ 3 < s₄ 7
    · have : Expr.val s₄ (.lt (.reg 3) (.reg 7)) ≠ 0 := by simp [Expr.val, c]
      rw [ite_eq_left this, Prog.run_set, max_eq_right c.le]; rfl
    · have : ¬Expr.val s₄ (.lt (.reg 3) (.reg 7)) ≠ 0 := by simp [Expr.val, c]
      rw [ite_eq_right this, Prog.run_set, max_eq_left (by omega)]; rfl
  rw [m3]
  have f3 : s₄ 3 = dmax (lvlDepth G k t) j := by rw [e 3 (by omega) (by omega) (by omega) (by omega), h3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Prog.run_set, Expr.val, Function.update_apply] <;>
    simp only [show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 3 by omega, show (1 : ℕ) ≠ 2 by omega,
      show (1 : ℕ) ≠ 3 by omega, show (2 : ℕ) ≠ 3 by omega, show (3 : ℕ) ≠ 2 by omega,
      ite_false, ite_true]
  · rw [e 0 (by omega) (by omega) (by omega) (by omega), h0]
  · rw [e 1 (by omega) (by omega) (by omega) (by omega), h1]
  · rw [e 2 (by omega) (by omega) (by omega) (by omega), h2]
  · rw [f3, v7]; rfl

theorem depthCore_eval (G : Prog) (k t : ℕ) :
    (depthCore G).eval [k, t] = dmax (lvlDepth G k t) (k + 1) := by
  have hl := BagPlace.loop_inv (.add (.reg 0) (.lit 1)) (depthBody G) (DInvS G k t) (Store.ofList [k, t])
    (fun _ _ _ h ↦ depthBody_inv G h) (by simp [DInvS, Store.ofList, dmax])
  have hv : Expr.val (Store.ofList [k, t]) (.add (.reg 0) (.lit 1)) = k + 1 := by
    simp [Expr.val, Store.ofList]
  rw [hv] at hl
  unfold Prog.eval
  rw [depthCore, Prog.run_seq, Prog.run_set]
  simp only [Function.update_self, Expr.val]
  exact hl.2.2.2

theorem depthP_eval (G : Prog) (k t : ℕ) (xs : List ℕ) :
    (depthP G).eval (k :: t :: xs) = dmax (lvlDepth G k t) (k + 1) := by
  rw [← depthCore_eval]
  unfold Prog.eval
  simp [depthP, Prog.run_call', Expr.val, Store.ofList]
  rfl

end BagStage

end Uniform

end
