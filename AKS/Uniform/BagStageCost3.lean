module
/-
  # One Stage of the Bag Tree: Cost of the Depth Program

  `depthCore_cost`: the maximum over the `k + 1` levels costs at most
  `(k + 1) (3 lvlCost k + Gc + 20 smallCost S₁ + 11) + 2 smallCost S₁ + 2`, given a bound `Gc` on
  the inner depth program at each level's inputs, with registers below `2^S₁`,
  `S₁ = SS k + Gc + 1` (`depthS`).
-/

public import AKS.Uniform.BagStageCost2

@[expose] public section

namespace Uniform

namespace BagStage

open BagPlace

/-- The register bound of the depth program. -/
def depthS (k Gc : ℕ) : ℕ := SS k + Gc + 1

theorem SS_le_depthS (k Gc : ℕ) : SS k ≤ depthS k Gc := by unfold depthS; omega

theorem selL_size {k t l : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) :
    ∀ x ∈ (selL k t l).enc, x.size ≤ SS k := by
  obtain ⟨h1, h2, h3⟩ := selL_lt ht hl
  intro x hx
  simp only [SelIdx.enc, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> apply Nat.size_le.mpr <;> omega

theorem lvlParam_val {k t l r : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) (hr : r < 3) :
    lvlParam.eval [k, t, l, r] < 2 ^ SS k := by
  rw [lvlParam_eval _ _ _ _ hr]
  obtain ⟨h1, h2, h3⟩ := selL_lt ht hl
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
    simp only [SelIdx.enc, List.getD_cons_zero, List.getD_cons_succ] <;> omega

theorem depthBody_step (G : Prog) {k t j Gc : ℕ} (ht : t ≤ 3 * k + 3) (hj : j ≤ k)
    (hG : G.cost (selL k t j).enc ≤ Gc) {s : Store} (hs : DInvS G k t j s)
    (hb : Bnd (depthS k Gc) s) :
    ((depthBody G).run s).2 ≤ 3 * lvlCost k + Gc + 20 * smallCost (depthS k Gc) + 10 ∧
      Bnd (depthS k Gc) ((depthBody G).run s).1 := by
  obtain ⟨h0, h1, h2, h3⟩ := hs
  have hS2 : 2 ≤ depthS k Gc := by unfold depthS SS; omega
  have hS1 : 1 ≤ depthS k Gc := by omega
  have hmono := SS_le_depthS k Gc
  have lift : ∀ {x}, x < 2 ^ SS k → x < 2 ^ depthS k Gc :=
    fun h ↦ h.trans_le (Nat.pow_le_pow_right (by norm_num) hmono)
  have ea : ∀ (u : Store) (c : ℕ), u 0 = k → u 1 = t → u 2 = j →
      ([.reg 0, .reg 1, .reg 2, .lit c] : List Expr).map (·.val u) = [k, t, j, c] :=
    fun u c a b d ↦ by simp [Expr.val, a, b, d]
  have lc : ∀ c < 3, lvlParam.cost [k, t, j, c] ≤ lvlCost k :=
    fun c hc ↦ lvlParam_cost ht hj (lt_SS (by omega))
  have c1 := call_step hS1 hb (P := lvlParam) (args := [.reg 0, .reg 1, .reg 2, .lit 0])
    (dst := 4) (C := lvlCost k) (bp_tinyAll hS2 (by decide))
    (by rw [ea s 0 h0 h1 h2]; exact lc 0 (by omega))
    (by rw [ea s 0 h0 h1 h2]; exact lift (lvlParam_val ht hj (by omega)))
  set s₁ := ((Prog.call lvlParam [.reg 0, .reg 1, .reg 2, .lit 0] 4).run s).1 with hs₁
  have a1 : ∀ i, i ≠ 4 → s₁ i = s i := fun i hi ↦ call_fst_ne hi
  have c2 := call_step hS1 c1.2 (P := lvlParam) (args := [.reg 0, .reg 1, .reg 2, .lit 1])
    (dst := 5) (C := lvlCost k) (bp_tinyAll hS2 (by decide))
    (by rw [ea s₁ 1 (by rw [a1 0 (by omega), h0]) (by rw [a1 1 (by omega), h1])
      (by rw [a1 2 (by omega), h2])]; exact lc 1 (by omega))
    (by rw [ea s₁ 1 (by rw [a1 0 (by omega), h0]) (by rw [a1 1 (by omega), h1])
      (by rw [a1 2 (by omega), h2])]; exact lift (lvlParam_val ht hj (by omega)))
  set s₂ := ((Prog.call lvlParam [.reg 0, .reg 1, .reg 2, .lit 1] 5).run s₁).1 with hs₂
  have a2 : ∀ i, i ≠ 4 → i ≠ 5 → s₂ i = s i := fun i h4 h5 ↦ by
    rw [hs₂, call_fst_ne h5, a1 i h4]
  have c3 := call_step hS1 c2.2 (P := lvlParam) (args := [.reg 0, .reg 1, .reg 2, .lit 2])
    (dst := 6) (C := lvlCost k) (bp_tinyAll hS2 (by decide))
    (by rw [ea s₂ 2 (by rw [a2 0 (by omega) (by omega), h0]) (by rw [a2 1 (by omega) (by omega), h1])
      (by rw [a2 2 (by omega) (by omega), h2])]; exact lc 2 (by omega))
    (by rw [ea s₂ 2 (by rw [a2 0 (by omega) (by omega), h0]) (by rw [a2 1 (by omega) (by omega), h1])
      (by rw [a2 2 (by omega) (by omega), h2])]; exact lift (lvlParam_val ht hj (by omega)))
  set s₃ := ((Prog.call lvlParam [.reg 0, .reg 1, .reg 2, .lit 2] 6).run s₂).1 with hs₃
  have a3 : ∀ i, i ≠ 4 → i ≠ 5 → i ≠ 6 → s₃ i = s i := fun i h4 h5 h6 ↦ by
    rw [hs₃, call_fst_ne h6, a2 i h4 h5]
  have eg : ([.reg 4, .reg 5, .reg 6] : List Expr).map (·.val s₃) = (selL k t j).enc := by
    have v4 : s₃ 4 = (selL k t j).m := by
      rw [hs₃, call_fst_ne (by omega), hs₂, call_fst_ne (by omega), hs₁, call_fst_self,
        ea s 0 h0 h1 h2, lvlParam_eval _ _ _ _ (by norm_num)]; rfl
    have v5 : s₃ 5 = (selL k t j).a := by
      rw [hs₃, call_fst_ne (by omega), hs₂, call_fst_self,
        ea s₁ 1 (by rw [a1 0 (by omega), h0]) (by rw [a1 1 (by omega), h1])
          (by rw [a1 2 (by omega), h2]), lvlParam_eval _ _ _ _ (by norm_num)]; rfl
    have v6 : s₃ 6 = (selL k t j).b := by
      rw [hs₃, call_fst_self,
        ea s₂ 2 (by rw [a2 0 (by omega) (by omega), h0]) (by rw [a2 1 (by omega) (by omega), h1])
          (by rw [a2 2 (by omega) (by omega), h2]), lvlParam_eval _ _ _ _ (by norm_num)]; rfl
    simp only [List.map_cons, List.map_nil, Expr.val, v4, v5, v6]; rfl
  have c4 := call_step hS1 c3.2 (P := G) (args := [.reg 4, .reg 5, .reg 6]) (dst := 7) (C := Gc)
    (bp_tinyAll hS2 (by decide)) (by rw [eg]; exact hG)
    (by
      rw [eg]
      have := Prog.size_eval_le G _ _ (selL_size ht hj)
      have h' : (G.eval (selL k t j).enc).size ≤ depthS k Gc := by unfold depthS; omega
      exact Nat.size_le.mp h')
  set s₄ := ((Prog.call G [.reg 4, .reg 5, .reg 6] 7).run s₃).1 with hs₄
  have i1 := ite_step hS1 c4.2 (bp_tiny hS2 (e := .lt (.reg 3) (.reg 7)) (by decide))
    (A := smallCost (depthS k Gc) + 1)
    (set_step hS1 c4.2 (i := 3) (e := .reg 7) (bp_tiny hS2 (by decide))
      (by simp only [Expr.val]; exact c4.2 7))
    (set_step hS1 c4.2 (i := 3) (e := .reg 3) (bp_tiny hS2 (by decide))
      (by simp only [Expr.val]; exact c4.2 3))
  set s₅ := ((Prog.ite (.lt (.reg 3) (.reg 7)) (.set 3 (.reg 7)) (.set 3 (.reg 3))).run s₄).1
    with hs₅
  have v2 : s₅ 2 = j := by
    have : s₄ 2 = j := by rw [hs₄, call_fst_ne (by omega), a3 2 (by omega) (by omega) (by omega), h2]
    rw [hs₅, Prog.run_ite]
    split <;> simp [Prog.run_set, this]
  have i2 := set_step hS1 i1.2 (i := 2) (bp_tiny hS2 (e := .add (.reg 2) (.lit 1)) (by decide))
    (by simp only [Expr.val]; rw [v2]; exact lift (lt_SS (by omega)))
  simp only [List.length_cons, List.length_nil] at c1 c2 c3 c4
  have h := seq_step ⟨c1.1, c1.2⟩ (seq_step ⟨c2.1, c2.2⟩ (seq_step ⟨c3.1, c3.2⟩
    (seq_step ⟨c4.1, c4.2⟩ (seq_step ⟨i1.1, i1.2⟩ i2))))
  rw [depthBody]
  exact ⟨h.1.trans (by omega), h.2⟩

/-- The cost bound of `depthCore`. -/
def depthCost (k Gc : ℕ) : ℕ :=
  (k + 1) * (3 * lvlCost k + Gc + 20 * smallCost (depthS k Gc) + 11) +
    3 * smallCost (depthS k Gc) + 3

theorem depthCore_cost (G : Prog) {k t Gc : ℕ} (ht : t ≤ 3 * k + 3)
    (hG : ∀ l ≤ k, G.cost (selL k t l).enc ≤ Gc) :
    (depthCore G).cost [k, t] ≤ depthCost k Gc := by
  have hS2 : 2 ≤ depthS k Gc := by unfold depthS SS; omega
  have hS1 : 1 ≤ depthS k Gc := by omega
  have lift : ∀ {x}, x < 2 ^ SS k → x < 2 ^ depthS k Gc :=
    fun h ↦ h.trans_le (Nat.pow_le_pow_right (by norm_num) (SS_le_depthS k Gc))
  have hσ : Bnd (depthS k Gc) (Store.ofList [k, t]) :=
    ofList_lt (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; rintro x (rfl | rfl)
      <;> exact lift (lt_SS (by omega)))
  have l1 := bp_loop hS1 hσ (n := .add (.reg 0) (.lit 1)) (body := depthBody G)
    (bp_tiny hS2 (by decide)) (DInvS G k t) (by simp [DInvS, Store.ofList, dmax])
    (N := k + 1) (by simp [Expr.val, Store.ofList])
    (fun j hj s hs hb ↦ by
      have hj' : j ≤ k := by simp [Expr.val, Store.ofList] at hj; omega
      have d := depthBody_step G ht hj' (hG j hj') hs hb
      exact ⟨d.1, d.2, depthBody_inv G hs⟩)
  have s1 := set_step hS1 l1.2 (i := 0) (bp_tiny hS2 (e := .reg 3) (by decide))
    (by simp only [Expr.val]; exact l1.2 3)
  have h := seq_step ⟨l1.1, l1.2⟩ s1
  have e : (k + 1) * (3 * lvlCost k + Gc + 20 * smallCost (depthS k Gc) + 10 + 1) =
      (k + 1) * (3 * lvlCost k + Gc + 20 * smallCost (depthS k Gc) + 11) := rfl
  unfold Prog.cost
  rw [depthCore]
  exact h.1.trans (by unfold depthCost; omega)

end BagStage

end Uniform

end
