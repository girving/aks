module
/-
  # Looking Up a Port Quaternion

  The ports of the LPS graph of degree `p + 1` are a fixed list of integer quaternions
  (`LPS.shellList p`). For a fixed list `L`, `entryProg f L` maps inputs `q, i` to the value
  mod `q` of the coordinate `f L[i]`, by comparing `i` with each index in turn: cost linear in
  `L.length`, a constant once the degree is fixed, and quadratic in the bit length of `q`.
-/
public import AKS.Uniform.ExprBound
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Uniform

/-- The value of the integer `e` mod `q = σ 0`. -/
def intE (e : ℤ) : Expr :=
  if 0 ≤ e then .mod (.lit e.toNat) (.reg 0)
  else .mod (.sub (.reg 0) (.mod (.lit (-e).toNat) (.reg 0))) (.reg 0)

/-- A number below `q` that casts to `z` is `z.val`. -/
theorem eq_val_of_cast {q n : ℕ} {z : ZMod q} (hn : n < q) (h : (n : ZMod q) = z) : n = z.val := by
  rw [← h, ZMod.val_cast_of_lt hn]

theorem intE_val (σ : Store) (hq : 0 < σ 0) (e : ℤ) : (intE e).val σ = (e : ZMod (σ 0)).val := by
  unfold intE
  split
  · rename_i h
    simp only [Expr.val]
    rw [← ZMod.val_natCast, show ((e.toNat : ℕ) : ZMod (σ 0)) = (e : ZMod (σ 0)) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h]]
  · rename_i h
    simp only [Expr.val]
    apply eq_val_of_cast (Nat.mod_lt _ hq)
    have hm : (-e).toNat % σ 0 ≤ σ 0 := (Nat.mod_lt _ hq).le
    rw [ZMod.natCast_mod, Nat.cast_sub hm, ZMod.natCast_self, ZMod.natCast_mod, zero_sub,
      ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg, neg_neg]

/-- Compare register `1` with `k, k + 1, …` and output coordinate `f` of the matching entry. -/
def entryAux (f : ℤ × ℤ × ℤ × ℤ → ℤ) : ℕ → List (ℤ × ℤ × ℤ × ℤ) → Prog
  | _, [] => .set 0 (.lit 0)
  | k, t :: L => .ite (.eq (.reg 1) (.lit k)) (.set 0 (intE (f t))) (entryAux f (k + 1) L)

/-- Coordinate `f` of `L[i]` mod `q`, from inputs `q, i`. -/
def entryProg (f : ℤ × ℤ × ℤ × ℤ → ℤ) (L : List (ℤ × ℤ × ℤ × ℤ)) : Prog := entryAux f 0 L

theorem entryAux_run (f : ℤ × ℤ × ℤ × ℤ → ℤ) (σ : Store) (hq : 0 < σ 0) :
    ∀ (L : List (ℤ × ℤ × ℤ × ℤ)) (k j : ℕ) (hj : j < L.length), σ 1 = k + j →
      ((entryAux f k L).run σ).1 0 = (f L[j] : ZMod (σ 0)).val
  | [], _, _, hj, _ => absurd hj (by simp)
  | t :: L, k, j, hj, hi => by
    simp only [entryAux, Prog.run_ite, Expr.val]
    rcases j with _ | j
    · simp only [hi, Nat.add_zero, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
        Prog.run_set, Function.update_self, List.getElem_cons_zero]
      exact intE_val σ hq _
    · have hne : σ 1 ≠ k := by omega
      simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false, List.getElem_cons_succ]
      exact entryAux_run f σ hq L (k + 1) j (by simpa using hj) (by omega)

theorem entryProg_eval (f : ℤ × ℤ × ℤ × ℤ → ℤ) (L : List (ℤ × ℤ × ℤ × ℤ)) {q i : ℕ} (hq : 0 < q)
    (hi : i < L.length) : (entryProg f L).eval [q, i] = (f L[i] : ZMod q).val :=
  entryAux_run f (Store.ofList [q, i]) hq L 0 i hi (by simp [Store.ofList])

/-! **Cost** -/

theorem intE_cost {S₀ : ℕ} (hS : 1 ≤ S₀) {σ : Store} (hσ : ∀ i, σ i < 2 ^ S₀) {e : ℤ}
    (he : e.natAbs < 2 ^ S₀) : (intE e).cost σ ≤ 343 * (S₀ + 1) ^ 2 := by
  unfold intE
  split
  · have h := Expr.cost_le_uniform hS hσ (.mod (.lit e.toNat) (.reg 0))
      (by simp only [Expr.maxLit]; omega)
    simp only [Expr.nodes] at h
    nlinarith
  · have h := Expr.cost_le_uniform hS hσ (.mod (.sub (.reg 0) (.mod (.lit (-e).toNat) (.reg 0)))
      (.reg 0)) (by simp only [Expr.maxLit]; omega)
    simp only [Expr.nodes] at h
    nlinarith

/-- The cost bound of a lookup in a list of length `n`. -/
def entryCost (S₀ n : ℕ) : ℕ := n * (370 * (S₀ + 1) ^ 2 + 2) + 2

theorem entryAux_cost {S₀ : ℕ} (hS : 1 ≤ S₀) (f : ℤ × ℤ × ℤ × ℤ → ℤ) {σ : Store}
    (hσ : ∀ i, σ i < 2 ^ S₀) : ∀ (L : List (ℤ × ℤ × ℤ × ℤ)) (k : ℕ), k + L.length ≤ 2 ^ S₀ →
      (∀ t ∈ L, (f t).natAbs < 2 ^ S₀) → ((entryAux f k L).run σ).2 ≤ entryCost S₀ L.length
  | [], _, _, _ => by simp [entryAux, entryCost, Expr.cost]
  | t :: L, k, hk, hL => by
    have ih := entryAux_cost hS f hσ L (k + 1) (by simp at hk; omega)
      fun t ht ↦ hL t (List.mem_cons_of_mem _ ht)
    have c0 := Expr.cost_le_uniform hS hσ (.eq (.reg 1) (.lit k))
      (by simp only [Expr.maxLit]; simp at hk; omega)
    simp only [Expr.nodes] at c0
    have c1 := intE_cost hS hσ (hL t List.mem_cons_self)
    have c0' : 3 * (S₀ * 3 + 1) ^ 2 ≤ 27 * (S₀ + 1) ^ 2 := by nlinarith
    simp only [entryAux, Prog.run_ite]
    unfold entryCost at ih ⊢
    simp only [List.length_cons]
    split
    · simp only [Prog.run_set]
      nlinarith
    · nlinarith

theorem entryProg_cost {S₀ : ℕ} (hS : 1 ≤ S₀) (f : ℤ × ℤ × ℤ × ℤ → ℤ) (L : List (ℤ × ℤ × ℤ × ℤ))
    {q i : ℕ} (hq : q < 2 ^ S₀) (hi : i < 2 ^ S₀) (hL : L.length ≤ 2 ^ S₀)
    (hf : ∀ t ∈ L, (f t).natAbs < 2 ^ S₀) : (entryProg f L).cost [q, i] ≤ entryCost S₀ L.length :=
  entryAux_cost hS f (ofList_lt (by simp; omega)) L 0 (by omega) hf

end Uniform

end
