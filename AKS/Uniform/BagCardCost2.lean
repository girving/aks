module
/-
  # The Cost of the Bag Sizes

  `bagCardProg_cost`: `bagCardProg` on inputs `k, t, l` costs at most `bagCardCost S₀ k t` when
  `S₀` exceeds `(k + 1)^2` and the fringe sizes; `bagCardProg_cost_poly`: at most
  `10^16 (k + 1)^8` for `t ≤ 3k + 3` (every stage up to `numStages`) and `l ≤ k`.
-/

public import AKS.Uniform.BagCardCost

@[expose] public section

namespace Uniform

variable {S₀ : ℕ}

def bagCardCost (S₀ k t : ℕ) : ℕ :=
  8 * (k + 1 + 3) ^ 3 + 8 * (k + 3) ^ 3 + 3 * smallCost S₀ + 3 +
    (t * (outerCost S₀ k + 1) + smallCost S₀ + 1 + (ipowCost S₀ + 3 * smallCost S₀ + 2))

theorem bagCardProg_cost (hS : 11 ≤ S₀) {k t l : ℕ} (ht : k + 10 * t + 6 * (k + 1) < S₀)
    (hsq : (k + 1) * (k + 1) < S₀) (hl : l ≤ k) :
    bagCardProg.cost [k, t, l] ≤ bagCardCost S₀ k t := by
  have hS1 : 1 ≤ S₀ := by omega
  have hS2 : S₀ < 2 ^ S₀ := Nat.lt_two_pow_self
  have b0 : Bnd S₀ (Store.ofList [k, t, l]) := ofList_lt (by simp; omega)
  have c1 := call_step hS1 b0 (P := pow2Prog) (args := [.add (.reg 0) (.lit 1)]) (dst := 3)
    (C := 8 * (k + 1 + 3) ^ 3) (tiny_cons (tiny_of hS (by decide) (by decide)) tiny_nil)
    (pow2Prog_cost (k + 1))
    (by show pow2Prog.eval [k + 1] < 2 ^ S₀; rw [pow2Prog_eval]; exact two_pow_lt (x := k + 1) (by omega))
  have c2 := call_step hS1 c1.2 (P := pow2Prog) (args := [.reg 0]) (dst := 4)
    (C := 8 * (k + 3) ^ 3) (tiny_cons (tiny_reg 0) tiny_nil)
    (by
      simp only [List.map_cons, List.map_nil, Expr.val]
      rw [call_fst_ne (j := 0) (dst := 3) (by omega)]; exact pow2Prog_cost k)
    (by
      simp only [List.map_cons, List.map_nil, Expr.val]
      rw [call_fst_ne (j := 0) (dst := 3) (by omega), pow2Prog_eval]; exact two_pow_lt (x := k) (by omega))
  have c3 := set_step hS1 c2.2 (i := 5) (e := .lit 0) (tiny_of hS (by decide) (by decide))
    (by show 0 < 2 ^ S₀; positivity)
  have pre := seq_step c1 (seq_step c2 c3)
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := bagPre_facts k t l
  set σ := (bagPre.run (Store.ofList [k, t, l])).1 with hσ
  have bσ : Bnd S₀ σ := pre.2
  have inv := outerStep_iter k σ p0 p3 (by rw [p4, rowEnc_bagCard_zero]) p5
  have step : ∀ τ < t, Bnd S₀ (outerStep^[τ] σ) →
      (outerBody.run (outerStep^[τ] σ)).2 ≤ outerCost S₀ k ∧
        Bnd S₀ (outerBody.run (outerStep^[τ] σ)).1 := fun τ hτ hb ↦ by
    obtain ⟨g, g4, g5⟩ := inv τ
    exact outerBody_cost hS (by omega) hsq hb (by rw [g 0 (by omega), p0])
      (by rw [g 3 (by omega), p3]) g4 g5
  have hB : ∀ τ ≤ t, Bnd S₀ (outerStep^[τ] σ) := by
    intro τ hτ
    induction τ with
    | zero => exact bσ
    | succ τ ih =>
      rw [Function.iterate_succ_apply']
      exact (step τ (by omega) (ih (by omega))).2
  have hv : Expr.val σ (.reg 1) = t := p1
  have c4 := loop_step hS1 bσ (n := .reg 1) (body := outerBody) (f := outerStep) (fun _ ↦ rfl)
    (tiny_reg 1) (N := t) (c := outerCost S₀ k) (le_of_eq hv)
    (fun τ hτ ↦ (step τ (hv ▸ hτ) (hB τ (by have := hv ▸ hτ; omega))).1)
    (by rw [hv]; exact hB t le_rfl)
  have hL : ((Prog.loop (.reg 1) outerBody).run σ).1 = outerStep^[t] σ := by
    rw [Prog.run_loop]; dsimp only; rw [Prog.iter_fst _ outerStep (fun _ ↦ rfl), hv]
  have f3 : ((Prog.loop (.reg 1) outerBody).run σ).1 3 = 2 ^ (k + 1) := by
    rw [hL, (inv t).1 3 (by omega), p3]
  have f2 : ((Prog.loop (.reg 1) outerBody).run σ).1 2 = l := by
    rw [hL, (inv t).1 2 (by omega), p2]
  have hm : [Expr.reg 3, .reg 2].map (·.val ((Prog.loop (.reg 1) outerBody).run σ).1) =
      [2 ^ (k + 1), l] := by
    simp only [List.map_cons, List.map_nil, Expr.val, f3, f2]
  have hBl : (2 ^ (k + 1)) ^ l < 2 ^ S₀ := rowB_lt (by omega) hsq
  have c5 := call_step hS1 c4.2 (P := ipowProg) (args := [.reg 3, .reg 2]) (dst := 10)
    (C := ipowCost S₀) (tiny_cons (tiny_reg 3) (tiny_cons (tiny_reg 2) tiny_nil))
    (by
      rw [hm]
      exact ipowProg_cost hS (lt_of_le_of_lt (Nat.le_self_pow (by omega) _)
        (rowB_lt (j := k + 1) le_rfl hsq)) (Nat.one_le_two_pow) hBl (by omega))
    (by rw [hm, ipowProg_eval]; exact hBl)
  have c6 := set_step hS1 c5.2 (i := 0) (e := .mod (.div (.reg 4) (.reg 10)) (.reg 3))
    (tiny_of hS (by decide) (by decide)) (by
      simp only [Expr.val]
      exact lt_of_le_of_lt (le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)) (c5.2 4))
  have hh := seq_step pre (seq_step c4 (seq_step c5 c6))
  simp only [List.length_cons, List.length_nil] at hh
  exact le_trans hh.1 (by unfold bagCardCost; omega)

/-! **Polynomial bound** -/

theorem bagCardProg_cost_poly {k t l : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k) :
    bagCardProg.cost [k, t, l] ≤ 10 ^ 16 * (k + 1) ^ 8 := by
  have e2 : (k + 2) ^ 2 = k * k + 4 * k + 4 := by ring
  have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
  have c := bagCardProg_cost (S₀ := 64 * (k + 2) ^ 2) (by omega) (t := t) (by omega)
    (by rw [e1, e2]; omega) hl
  obtain ⟨U, hU⟩ : ∃ U, (64 * (k + 2) ^ 2 + 1) ^ 3 = U := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := by rw [← hU]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨s1, s2, s3⟩ := smallCost_le (64 * (k + 2) ^ 2)
  have hf := fringeCost_le (64 * (k + 2) ^ 2)
  rw [hU] at s1 s2 s3 hf
  have hip : ipowCost (64 * (k + 2) ^ 2) ≤ 5 * 10 ^ 6 * U := by
    have e : 64 * (k + 2) ^ 2 * (smallCost (64 * (k + 2) ^ 2) + 1 + 1) =
        64 * (k + 2) ^ 2 * smallCost (64 * (k + 2) ^ 2) + 2 * (64 * (k + 2) ^ 2) := by ring
    unfold ipowCost; rw [e]; omega
  have hI : innerCost (64 * (k + 2) ^ 2) + 1 ≤ 16 * 10 ^ 7 * U := by
    unfold innerCost cellCost; omega
  have hXU : U ≤ (k + 1) * U := Nat.le_mul_of_pos_left _ (by omega)
  have a1 : (k + 1) * (innerCost (64 * (k + 2) ^ 2) + 1) ≤ 16 * 10 ^ 7 * ((k + 1) * U) := by
    calc (k + 1) * (innerCost (64 * (k + 2) ^ 2) + 1) ≤ (k + 1) * (16 * 10 ^ 7 * U) :=
          Nat.mul_le_mul_left _ hI
      _ = 16 * 10 ^ 7 * ((k + 1) * U) := by ring
  have hO : outerCost (64 * (k + 2) ^ 2) k + 1 ≤ 17 * 10 ^ 7 * ((k + 1) * U) := by
    unfold outerCost; omega
  have a2 : t * (outerCost (64 * (k + 2) ^ 2) k + 1) ≤ 51 * 10 ^ 7 * ((k + 1) * ((k + 1) * U)) := by
    calc t * (outerCost (64 * (k + 2) ^ 2) k + 1) ≤ (3 * (k + 1)) * (17 * 10 ^ 7 * ((k + 1) * U)) :=
          Nat.mul_le_mul (by omega) hO
      _ = 51 * 10 ^ 7 * ((k + 1) * ((k + 1) * U)) := by ring
  have hS1 : 64 * (k + 2) ^ 2 + 1 ≤ 257 * (k + 1) ^ 2 := by nlinarith
  have hU6 : U ≤ 16974593 * (k + 1) ^ 6 := by
    rw [← hU]
    calc (64 * (k + 2) ^ 2 + 1) ^ 3 ≤ (257 * (k + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left hS1 3
      _ = 16974593 * (k + 1) ^ 6 := by ring
  have a3 : (k + 1) * ((k + 1) * U) ≤ 16974593 * (k + 1) ^ 8 := by
    calc (k + 1) * ((k + 1) * U) ≤ (k + 1) * ((k + 1) * (16974593 * (k + 1) ^ 6)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hU6)
      _ = 16974593 * (k + 1) ^ 8 := by ring
  have hXU2 : U ≤ (k + 1) * ((k + 1) * U) :=
    le_trans hXU (Nat.le_mul_of_pos_left _ (by omega))
  have p1 : 8 * (k + 1 + 3) ^ 3 ≤ 512 * (k + 1) ^ 8 := by
    calc 8 * (k + 1 + 3) ^ 3 ≤ 8 * (4 * (k + 1)) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ = 512 * (k + 1) ^ 3 := by ring
      _ ≤ 512 * (k + 1) ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have p2 : 8 * (k + 3) ^ 3 ≤ 512 * (k + 1) ^ 8 :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)) p1
  unfold bagCardCost at c
  omega

end Uniform

end
