module
/-
  # The Cost of LPS Routing

  `routeProg p T` and `routeInvProg p T` cost at most `routeC p T · (B + 1)^3` on inputs below
  `2^B`: each round adds one column map (`lpsC (p k)`) and a few small steps.
-/
public import AKS.Uniform.LPSRoute

@[expose] public section

namespace Uniform

open LPS

variable {q R : ℕ}

/-- The cost constant of `T` rounds of degrees `p 0, …, p (T - 1)`. -/
def routeC (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | T + 1 => routeC (fun k ↦ p (k + 1)) T + lpsC (p 0) + 10 ^ 7 * (p 0 + 4) ^ 2

/-- The small steps of one round fit in `10^7 (p + 4)^2 (B + 1)^3`. -/
theorem round_small_le (p B : ℕ) :
    8 * smallCost (B + p + 3) + 3 ≤ 10 ^ 7 * (p + 4) ^ 2 * (B + 1) ^ 3 := by
  unfold smallCost
  have hx : B + p + 3 + 1 ≤ (p + 4) * (B + 1) := by
    have : B ≤ (p + 4) * B := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_succ]; omega
  have h2 := Nat.pow_le_pow_left hx 2
  rw [mul_pow] at h2
  have h3 : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : (p + 4) ^ 2 * (B + 1) ^ 2 ≤ (p + 4) ^ 2 * (B + 1) ^ 3 := Nat.mul_le_mul_left _ h3
  have h5 : 1 ≤ (p + 4) ^ 2 * (B + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.mul_assoc]
  omega

theorem tiny_mod_lit {S₀ c : ℕ} (j : ℕ) (h : c < 2 ^ S₀) : (Expr.mod (.reg j) (.lit c)).Tiny S₀ :=
  ⟨by simp [Expr.nodes], by simp only [Expr.maxLit]; exact max_lt (Nat.two_pow_pos _) h⟩

theorem tiny_sub_one {S₀ : ℕ} (hS : 1 ≤ S₀) (j : ℕ) : (Expr.sub (.reg j) (.lit 1)).Tiny S₀ :=
  ⟨by simp [Expr.nodes], by
    simp only [Expr.maxLit]
    have : 2 ≤ 2 ^ S₀ := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) hS
    omega⟩

theorem tiny_eq_zero {S₀ : ℕ} (j : ℕ) : (Expr.eq (.reg j) (.lit 0)).Tiny S₀ :=
  ⟨by simp [Expr.nodes], by simp only [Expr.maxLit]; simp⟩

theorem routeProg_cost (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp4 : ∀ k, p k % 4 = 1)
    [Fact q.Prime] (hpq : ∀ k, p k ≠ q) (h5 : q % 8 = 5) {B : ℕ} (hqB : q < 2 ^ B) (T : ℕ)
    {t : ℕ} (ht : t ≤ T) (htB : t < 2 ^ B) (r : Fin R) (hrB : r.val < 2 ^ B) (v : Fin (q + 1)) :
    (routeProg p T).cost [q, v, r, t] ≤ routeC p T * (B + 1) ^ 3 := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  induction T generalizing p t v with
  | zero =>
    have : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    change Expr.cost _ (.reg 1) + 1 ≤ 2 * (B + 1) ^ 3
    simp only [Expr.cost]; omega
  | succ T ih =>
    set S₀ := B + p 0 + 3
    have eB : 2 ^ B ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp0 : p 0 + 1 < 2 ^ S₀ := by
      have := Nat.lt_two_pow_self (n := p 0 + 1)
      have : 2 ^ (p 0 + 1) ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    set σ₀ := Store.ofList [q, v.val, r.val, t]
    have b0 : Bnd S₀ σ₀ := ofList_lt (by simp; omega)
    have hm : [Expr.reg 0, Expr.reg 1, Expr.reg 2, Expr.sub (Expr.reg 3) (Expr.lit 1)].map
        (·.val σ₀) = [q, v.val, r.val, t - 1] := rfl
    set P' := routeProg (fun k ↦ p (k + 1)) T
    have ev := routeProg_eval (fun k ↦ p (k + 1)) (fun k ↦ hp (k + 1)) (fun k ↦ hp4 (k + 1))
      (fun k ↦ hpq (k + 1)) h5 T (t := t - 1) (by omega) r v
    set w := route (lpsPerm (fun k ↦ p (k + 1)) (fun k ↦ hp (k + 1)) (fun k ↦ hp4 (k + 1))
      (fun k ↦ hpq (k + 1))) (t - 1) r v
    have ih' := ih (fun k ↦ p (k + 1)) (fun k ↦ hp (k + 1)) (fun k ↦ hp4 (k + 1))
      (fun k ↦ hpq (k + 1)) (t := t - 1) (by omega) (by omega) v
    have c1 := call_step (by omega) b0 (P := P') (dst := 4)
      (C := routeC (fun k ↦ p (k + 1)) T * (B + 1) ^ 3)
      (args := [.reg 0, .reg 1, .reg 2, .sub (.reg 3) (.lit 1)])
      (tiny_cons (tiny_reg 0) (tiny_cons (tiny_reg 1) (tiny_cons (tiny_reg 2)
        (tiny_cons (tiny_sub_one (by omega) 3) tiny_nil))))
      (by rw [hm]; exact ih')
      (by rw [hm, ev]; have := w.isLt; omega)
    have g : ((Prog.call P' [.reg 0, .reg 1, .reg 2, .sub (.reg 3) (.lit 1)] 4).run σ₀).1 0 = q ∧
        ((Prog.call P' [.reg 0, .reg 1, .reg 2, .sub (.reg 3) (.lit 1)] 4).run σ₀).1 2 = r.val ∧
        ((Prog.call P' [.reg 0, .reg 1, .reg 2, .sub (.reg 3) (.lit 1)] 4).run σ₀).1 4 = w.val :=
      ⟨by rw [call_fst_ne (by omega)]; rfl, by rw [call_fst_ne (by omega)]; rfl,
        by rw [call_fst_self, hm, ev]⟩
    set σ₁ := ((Prog.call P' [.reg 0, .reg 1, .reg 2, .sub (.reg 3) (.lit 1)] 4).run σ₀).1
    set i : Fin (p 0 + 1) := ⟨r.val % (p 0 + 1), Nat.mod_lt _ (by omega)⟩
    have hwB : w.val < 2 ^ B := by have := w.isLt; omega
    have hm2 : [Expr.reg 0, Expr.reg 4, Expr.mod (Expr.reg 2) (Expr.lit (p 0 + 1))].map
        (·.val σ₁) = [q, w.val, i.val] := by
      simp only [List.map_cons, List.map_nil, Expr.val, g.1, g.2.1, g.2.2]; rfl
    have c2 := call_step (by omega) c1.2 (P := colProg (shellList (p 0))) (dst := 0)
      (C := lpsC (p 0) * (B + 1) ^ 3)
      (args := [.reg 0, .reg 4, .mod (.reg 2) (.lit (p 0 + 1))])
      (tiny_cons (tiny_reg 0) (tiny_cons (tiny_reg 4) (tiny_cons (tiny_mod_lit 2 hp0) tiny_nil)))
      (by rw [hm2]; exact colProg_cost_shell (hp 0) (hp4 0) hq hqB hwB i.isLt)
      (by rw [hm2, colProg_portPerm (hp 0) (hp4 0) (hpq 0) h5 w i]
          have := (portPerm (hp 0) (hp4 0) (hpq 0) i w).isLt; omega)
    simp only [List.length_cons, List.length_nil] at c1 c2
    have hs := seq_step c1 c2
    have ht0 := set_step (by omega) b0 (i := 0) (tiny_reg 1) (b0 1)
    have hi := ite_step (by omega) b0 (c := .eq (.reg 3) (.lit 0)) (tiny_eq_zero 3)
      ⟨le_trans ht0.1 (by omega), ht0.2⟩ hs
    have hsm : 8 * smallCost S₀ + 3 ≤ 10 ^ 7 * (p 0 + 4) ^ 2 * (B + 1) ^ 3 :=
      round_small_le (p 0) B
    change ((Prog.ite _ _ _).run σ₀).2 ≤ _
    refine le_trans hi.1 ?_
    simp only [routeC, Nat.add_mul]
    omega

theorem routeInvProg_cost (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp4 : ∀ k, p k % 4 = 1)
    [Fact q.Prime] (hpq : ∀ k, p k ≠ q) (h5 : q % 8 = 5) {B : ℕ} (hqB : q < 2 ^ B) (T : ℕ)
    {t : ℕ} (ht : t ≤ T) (htB : t < 2 ^ B) (r : Fin R) (hrB : r.val < 2 ^ B) (v : Fin (q + 1)) :
    (routeInvProg p T).cost [q, v, r, t] ≤ routeC p T * (B + 1) ^ 3 := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  induction T generalizing p t v with
  | zero =>
    have : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    change Expr.cost _ (.reg 1) + 1 ≤ 2 * (B + 1) ^ 3
    simp only [Expr.cost]; omega
  | succ T ih =>
    set S₀ := B + p 0 + 3
    have eB : 2 ^ B ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp0 : p 0 + 1 < 2 ^ S₀ := by
      have := Nat.lt_two_pow_self (n := p 0 + 1)
      have : 2 ^ (p 0 + 1) ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    set σ₀ := Store.ofList [q, v.val, r.val, t]
    have b0 : Bnd S₀ σ₀ := ofList_lt (by simp; omega)
    set i : Fin (p 0 + 1) := ⟨r.val % (p 0 + 1), Nat.mod_lt _ (by omega)⟩
    have hm : [Expr.reg 0, Expr.reg 1, Expr.mod (Expr.reg 2) (Expr.lit (p 0 + 1))].map
        (·.val σ₀) = [q, v.val, i.val] := rfl
    set u := (portPerm (hp 0) (hp4 0) (hpq 0) i).symm v
    have huB : u.val < 2 ^ B := by have := u.isLt; omega
    have c1 := call_step (by omega) b0 (P := colProg ((shellList (p 0)).map conj)) (dst := 4)
      (C := lpsC (p 0) * (B + 1) ^ 3)
      (args := [.reg 0, .reg 1, .mod (.reg 2) (.lit (p 0 + 1))])
      (tiny_cons (tiny_reg 0) (tiny_cons (tiny_reg 1) (tiny_cons (tiny_mod_lit 2 hp0) tiny_nil)))
      (by rw [hm]; exact colProg_cost_conj (hp 0) (hp4 0) hq hqB (by have := v.isLt; omega)
            i.isLt)
      (by rw [hm, colProg_portPerm_symm (hp 0) (hp4 0) (hpq 0) h5 v i]; omega)
    have g : ((Prog.call (colProg ((shellList (p 0)).map conj))
          [.reg 0, .reg 1, .mod (.reg 2) (.lit (p 0 + 1))] 4).run σ₀).1 0 = q ∧
        ((Prog.call (colProg ((shellList (p 0)).map conj))
          [.reg 0, .reg 1, .mod (.reg 2) (.lit (p 0 + 1))] 4).run σ₀).1 2 = r.val ∧
        ((Prog.call (colProg ((shellList (p 0)).map conj))
          [.reg 0, .reg 1, .mod (.reg 2) (.lit (p 0 + 1))] 4).run σ₀).1 3 = t ∧
        ((Prog.call (colProg ((shellList (p 0)).map conj))
          [.reg 0, .reg 1, .mod (.reg 2) (.lit (p 0 + 1))] 4).run σ₀).1 4 = u.val :=
      ⟨by rw [call_fst_ne (by omega)]; rfl, by rw [call_fst_ne (by omega)]; rfl,
        by rw [call_fst_ne (by omega)]; rfl,
        by rw [call_fst_self, hm, colProg_portPerm_symm (hp 0) (hp4 0) (hpq 0) h5 v i]⟩
    set σ₁ := ((Prog.call (colProg ((shellList (p 0)).map conj))
      [.reg 0, .reg 1, .mod (.reg 2) (.lit (p 0 + 1))] 4).run σ₀).1
    have hm2 : [Expr.reg 0, Expr.reg 4, Expr.reg 2, Expr.sub (Expr.reg 3) (Expr.lit 1)].map
        (·.val σ₁) = [q, u.val, r.val, t - 1] := by
      simp only [List.map_cons, List.map_nil, Expr.val, g.1, g.2.1, g.2.2.1, g.2.2.2]
    set P' := routeInvProg (fun k ↦ p (k + 1)) T
    have ih' := ih (fun k ↦ p (k + 1)) (fun k ↦ hp (k + 1)) (fun k ↦ hp4 (k + 1))
      (fun k ↦ hpq (k + 1)) (t := t - 1) (by omega) (by omega) u
    have ev := routeInvProg_eval (fun k ↦ p (k + 1)) (fun k ↦ hp (k + 1)) (fun k ↦ hp4 (k + 1))
      (fun k ↦ hpq (k + 1)) h5 T (t := t - 1) (by omega) r u
    have c2 := call_step (by omega) c1.2 (P := P') (dst := 0)
      (C := routeC (fun k ↦ p (k + 1)) T * (B + 1) ^ 3)
      (args := [.reg 0, .reg 4, .reg 2, .sub (.reg 3) (.lit 1)])
      (tiny_cons (tiny_reg 0) (tiny_cons (tiny_reg 4) (tiny_cons (tiny_reg 2)
        (tiny_cons (tiny_sub_one (by omega) 3) tiny_nil))))
      (by rw [hm2]; exact ih')
      (by rw [hm2, ev]; have := (Equiv.symm (route (lpsPerm (fun k ↦ p (k + 1))
            (fun k ↦ hp (k + 1)) (fun k ↦ hp4 (k + 1)) (fun k ↦ hpq (k + 1))) (t - 1) r) u).isLt
          omega)
    simp only [List.length_cons, List.length_nil] at c1 c2
    have hs := seq_step c1 c2
    have ht0 := set_step (by omega) b0 (i := 0) (tiny_reg 1) (b0 1)
    have hi := ite_step (by omega) b0 (c := .eq (.reg 3) (.lit 0)) (tiny_eq_zero 3)
      ⟨le_trans ht0.1 (by omega), ht0.2⟩ hs
    have hsm : 8 * smallCost S₀ + 3 ≤ 10 ^ 7 * (p 0 + 4) ^ 2 * (B + 1) ^ 3 :=
      round_small_le (p 0) B
    change ((Prog.ite _ _ _).run σ₀).2 ≤ _
    refine le_trans hi.1 ?_
    simp only [routeC, Nat.add_mul]
    omega

end Uniform

end
