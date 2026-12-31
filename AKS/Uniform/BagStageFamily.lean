module
/-
  # One Stage of the Bag Tree as a Uniform Family

  `stageFamily P`: stage `t` of the bag tree at `seiferasParams` on `2^k` wires, as a union over
  the bags of the separator family `sepAllFamily LPS.sepCfg P` (`SepAll.lean`), indexed by
  `StageIdx` (`k`, `t ≤ 3k + 3`, and the placement oracle's correctness `PlaceCorrect` at
  `(k, t)`, `BagPlace.lean`) with parameters `[k, t]`. The union's programs (`BagStageProgs.lean`)
  locate a wire's bag and rank by the placement oracle, give each bag's separator inputs, embed a
  bag's rank back by the inverse oracle, and give the depth as the maximum over the levels
  (`BagStageDepth.lean`). Every program costs at most `stageC Fc Fd (b + 1)^(stageE Fd)`
  (`Fc`, `Fd` the separator family's constants).

  `stageFamily_equiv`: the family's network is the comparators stage `t` emits, up to swapping
  comparators on disjoint wires.
-/

public import AKS.Uniform.BagStageCost4
public import AKS.Uniform.UnionCost

@[expose] public section

namespace Uniform

namespace BagStage

open BagPlace

/-- The index: `k`, a stage `t ≤ 3k + 3`, and the placement oracle right after `t` stages. -/
structure StageIdx where
  k : ℕ
  t : ℕ
  ht : t ≤ 3 * k + 3
  hP : PlaceCorrect seiferasParams k t

/-- The constant of the union's programs. -/
def stageC (Fc Fd : ℕ) : ℕ := stageK Fc * 65 ^ stageE Fd + 10 ^ 8

/-! **Costs on every input** -/

section Cost

variable {k t Fc Fd : ℕ} {xs : List ℕ}

theorem two_le_stageE (Fd : ℕ) : 2 ≤ stageE Fd := by unfold stageE; omega

/-- `B`, the inputs' bit length, is at least `k + 1`. -/
theorem k_succ_le_B : k + 1 ≤ (maxIn (2 ^ k :: k :: t :: xs)).size := by
  have := size_le_maxIn (x := 2 ^ k) (xs := 2 ^ k :: k :: t :: xs) List.mem_cons_self
  rwa [Nat.size_pow] at this

theorem bnd_B : Bnd ((maxIn (2 ^ k :: k :: t :: xs)).size + 1) (Store.ofList (k :: t :: xs)) :=
  ofList_lt fun x hx ↦ by
    have := size_le_maxIn (x := x) (xs := 2 ^ k :: k :: t :: xs) (List.mem_cons_of_mem _ hx)
    exact Nat.size_le.mp (by omega)

/-- A core bound in units of `stageP`, plus `n + 2 ≤ 6` small expressions, as the final
    polynomial. -/
theorem finish {A B : ℕ} (hk : k + 1 ≤ B)
    (hA : A ≤ stageK Fc * stageP Fd k + 6 * smallCost (B + 1) + 3) :
    A ≤ stageC Fc Fd * (B + 1) ^ stageE Fd := by
  have hE := two_le_stageE Fd
  have h1 : 1 ≤ (B + 1) ^ stageE Fd := Nat.one_le_pow _ _ (by omega)
  have h2 : (B + 1) ^ 2 ≤ (B + 1) ^ stageE Fd := Nat.pow_le_pow_right (by omega) hE
  have hs : smallCost (B + 1) ≤ 4 * 10 ^ 6 * (B + 1) ^ 2 := by
    unfold smallCost
    have : (B + 1 + 1) ^ 2 ≤ 4 * (B + 1) ^ 2 := by nlinarith
    omega
  have hp : stageP Fd k ≤ 65 ^ stageE Fd * (B + 1) ^ stageE Fd := by
    rw [stageP, mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hK := Nat.mul_le_mul_left (stageK Fc) hp
  have e : stageC Fc Fd * (B + 1) ^ stageE Fd =
      stageK Fc * (65 ^ stageE Fd * (B + 1) ^ stageE Fd) + 10 ^ 8 * (B + 1) ^ stageE Fd := by
    unfold stageC; ring
  omega

theorem range3 : (List.range 3).map (Store.ofList (k :: t :: xs)) = [k, t, Store.ofList xs 0] :=
  rfl

theorem range4 : (List.range 4).map (Store.ofList (k :: t :: xs)) =
    [k, t, Store.ofList xs 0, Store.ofList xs 1] :=
  rfl

theorem sc_mono {a b : ℕ} (h : a ≤ b) : smallCost a ≤ smallCost b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

/-- A guarded program of at most `4` inputs, given its core's bound where the guard holds. -/
theorem guard_final {g : Expr} {core : Prog} {n : ℕ} (hn : n ≤ 4)
    (hg : g.nodes ≤ 100 ∧ g.maxLit ≤ 2)
    (hc : g.val (Store.ofList (k :: t :: xs)) ≠ 0 →
      core.cost ((List.range n).map (Store.ofList (k :: t :: xs))) ≤ stageK Fc * stageP Fd k) :
    (guard g core n).cost ([k, t] ++ xs) ≤
      stageC Fc Fd * ((maxIn (2 ^ k :: ([k, t] ++ xs))).size + 1) ^ stageE Fd := by
  show (guard g core n).cost (k :: t :: xs) ≤
    stageC Fc Fd * ((maxIn (2 ^ k :: k :: t :: xs)).size + 1) ^ stageE Fd
  have hk := k_succ_le_B (k := k) (t := t) (xs := xs)
  have c := guard_cost (by omega) bnd_B hg hc
  have : (n + 2) * smallCost ((maxIn (2 ^ k :: k :: t :: xs)).size + 1) ≤
      6 * smallCost ((maxIn (2 ^ k :: k :: t :: xs)).size + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact finish hk (by omega)

theorem guard_wire (h : wireOk.val (Store.ofList (k :: t :: xs)) ≠ 0) :
    Store.ofList xs 0 < 2 ^ k := by
  have e : wireOk.val (Store.ofList (k :: t :: xs)) =
      if (Store.ofList xs 0).size < k + 1 then 1 else 0 := rfl
  rw [e] at h
  split_ifs at h with h'
  · exact size_lt_iff.mp h'
  · exact absurd rfl h

theorem guard_part {g : Expr}
    (h : (Expr.mul partOk g).val (Store.ofList (k :: t :: xs)) ≠ 0) :
    Store.ofList xs 0 < count k ∧ g.val (Store.ofList (k :: t :: xs)) ≠ 0 := by
  have e : (Expr.mul partOk g).val (Store.ofList (k :: t :: xs)) =
      (if (Store.ofList xs 0 + 1).size < k + 2 then 1 else 0) *
        g.val (Store.ofList (k :: t :: xs)) := rfl
  rw [e] at h
  split_ifs at h with h'
  · exact ⟨lt_count_iff.mpr (by omega), by simpa using h⟩
  · simp at h

theorem encCore_le (ht : t ≤ 3 * k + 3) {j r : ℕ} (hj : j < count k) (hr : r < 3) :
    encCore.cost [k, t, j, r] ≤ stageK Fc * stageP Fd k := by
  have hjS : j < 2 ^ SS k := by
    have := lt_pow_lvlOf j
    have := lvlOf_le hj
    exact lt_of_lt_of_le (by omega)
      (Nat.pow_le_pow_right (by norm_num) (by unfold SS; omega) : 2 ^ (lvlOf j + 1) ≤ _)
  have hσ : Bnd (SS k) (Store.ofList [k, t, j, r]) :=
    bnd4 (lt_SS (by omega)) (lt_SS ht) hjS (lt_SS (by omega))
  have ac := tiny_args_cost (by unfold SS; omega) hσ [.reg 0, .reg 1, lvlE 2, .reg 3]
    (bp_tinyAll (by unfold SS; omega) (by decide))
  have args : ([.reg 0, .reg 1, lvlE 2, .reg 3] : List Expr).map (·.val (Store.ofList [k, t, j, r]))
      = [k, t, lvlOf j, r] := by
    simp [Expr.val, lvlE, Store.ofList, lvlOf]
  have lc := lvlParam_cost ht (lvlOf_le hj) (lt_SS (k := k) (x := r) (by omega))
  have l2 := lvlCost_le_stageP (Fd := Fd) (k := k)
  have s := sc_le_stageP (Fd := Fd) (SS_succ_le k)
  have p1 := one_le_stageP (Fd := Fd) (k := k)
  have hK : 2 * 10 ^ 16 + 4 * 10 ^ 6 + 1 ≤ stageK Fc := by unfold stageK; omega
  have hK' := Nat.mul_le_mul_right (stageP Fd k) hK
  have e : (2 * 10 ^ 16 + 4 * 10 ^ 6 + 1) * stageP Fd k =
      2 * 10 ^ 16 * stageP Fd k + 4 * (10 ^ 6 * stageP Fd k) + stageP Fd k := by ring
  simp only [List.length_cons, List.length_nil] at ac
  unfold Prog.cost
  rw [encCore, Prog.call_cost, args]
  have : lvlParam.cost [k, t, lvlOf j, r] ≤ lvlCost k := lc
  omega

variable (ht : t ≤ 3 * k + 3)
include ht

theorem partP_cost :
    partP.cost ([k, t] ++ xs) ≤
      stageC Fc Fd * ((maxIn (2 ^ k :: ([k, t] ++ xs))).size + 1) ^ stageE Fd :=
  guard_final (by norm_num) (by decide) fun h ↦ by
    rw [range3]; exact partCore_le ht (guard_wire h)

theorem posP_cost :
    posP.cost ([k, t] ++ xs) ≤
      stageC Fc Fd * ((maxIn (2 ^ k :: ([k, t] ++ xs))).size + 1) ^ stageE Fd :=
  guard_final (by norm_num) (by decide) fun h ↦ by
    rw [range3]; exact rank_le ht (guard_wire h)

theorem encP_cost :
    encP.cost ([k, t] ++ xs) ≤
      stageC Fc Fd * ((maxIn (2 ^ k :: ([k, t] ++ xs))).size + 1) ^ stageE Fd :=
  guard_final (by norm_num) (by decide) fun h ↦ by
    obtain ⟨hj, hr⟩ := guard_part h
    have e : (Expr.lt (.reg 3) (.add (.lit 2) (.lit 1))).val (Store.ofList (k :: t :: xs)) =
        if Store.ofList xs 1 < 3 then 1 else 0 := rfl
    rw [e] at hr
    split_ifs at hr with hr'
    · rw [range4]; exact encCore_le ht hj hr'
    · exact absurd rfl hr

theorem embP_cost :
    embP.cost ([k, t] ++ xs) ≤
      stageC Fc Fd * ((maxIn (2 ^ k :: ([k, t] ++ xs))).size + 1) ^ stageE Fd :=
  guard_final (by norm_num) (by decide) fun h ↦ by
    obtain ⟨hj, ha⟩ := guard_part h
    have e : (Expr.lt (.size (.reg 3)) (.add (.reg 0) (.lit 1))).val
        (Store.ofList (k :: t :: xs)) = if (Store.ofList xs 1).size < k + 1 then 1 else 0 := rfl
    rw [e] at ha
    split_ifs at ha with ha'
    · rw [range4]; exact embCore_le ht hj (size_lt_iff.mp ha')
    · exact absurd rfl ha

theorem depthP_cost {G : Prog} (hG : ∀ l ≤ k, G.cost (selL k t l).enc ≤ stageGc Fc Fd k) :
    (depthP G).cost ([k, t] ++ xs) ≤
      stageC Fc Fd * ((maxIn (2 ^ k :: ([k, t] ++ xs))).size + 1) ^ stageE Fd := by
  show (depthP G).cost (k :: t :: xs) ≤
    stageC Fc Fd * ((maxIn (2 ^ k :: k :: t :: xs)).size + 1) ^ stageE Fd
  have hk := k_succ_le_B (k := k) (t := t) (xs := xs)
  have hb := bnd_B (k := k) (t := t) (xs := xs)
  have ac := tiny_args_cost (by omega) hb [.reg 0, .reg 1] (bp_tinyAll (by omega) (by decide))
  have dc := depthCore_cost G ht hG
  have d2 := depthCost_le (k := k) (Fc := Fc) (Fd := Fd)
  simp only [List.length_cons, List.length_nil] at ac
  refine finish hk ?_
  unfold Prog.cost
  rw [depthP, Prog.call_cost]
  have e : ([.reg 0, .reg 1] : List Expr).map (·.val (Store.ofList (k :: t :: xs))) = [k, t] := rfl
  rw [e]
  omega

end Cost

end BagStage

end Uniform

end
