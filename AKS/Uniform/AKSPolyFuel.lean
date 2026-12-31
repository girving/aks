module
/-
  # Polynomial Arithmetic Programs: Fuel

  `Fuel` bounds for `kredProg`, `kmulProg` and `kpowProg`: every value stays below
  `2 x^r` (the fold of a product of two reduced polynomials), so `2 x^r < 2^S` suffices.
-/

public import AKS.Uniform.AKSPoly
public import AKS.Uniform.AKSOrder

@[expose] public section

namespace Uniform

open Prog Polynomial

theorem sum_digits_lt {x : ℕ} (a : ℕ → ℕ) (ha : ∀ k, a k < x) :
    ∀ j, ∑ k ∈ Finset.range j, a k * x ^ k < x ^ j
  | 0 => by simp
  | j + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := sum_digits_lt a ha j
    have h2 : a j * x ^ j + x ^ j ≤ x * x ^ j := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (ha j)
    nlinarith

theorem kredProg_fuel {K S F n r x : ℕ} (hn : 1 ≤ n) (hnx : n ≤ x) (hr : r ≤ K)
    (hF : F < 2 ^ S) (hxr : x ^ r < 2 ^ S) (hx : x < 2 ^ S) :
    Fuel K S kredProg (Store.ofList [F, n, r, x]) := by
  have hx1 : 1 ≤ x := le_trans hn hnx
  have s2 : kredStart F n r x 2 = r := by simp [kredStart, kredInit, Store.ofList]
  have hdig : ∀ k, F / x ^ k % x % n < x := fun k ↦ lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hnx
  refine fuel_init_loop (f := kredStep) (τ := kredStart F n r x) (fun _ ↦ rfl) rfl ?_ ?_ ?_ ?_
  · refine fuel_seq (fuel_set_of ?_) (fuel_set_of ?_) <;> simp only [Expr.val] <;> omega
  · show kredStart F n r x 2 ≤ K
    rw [s2]; exact hr
  · intro j hj
    change j < kredStart F n r x 2 at hj
    rw [s2] at hj
    obtain ⟨h0, h1, -, h3, h5, h4⟩ := kredStep_iter F n r x j
    obtain ⟨_, _, _, _, h5', h4'⟩ := kredStep_iter F n r x (j + 1)
    rw [Function.iterate_succ_apply'] at h5' h4'
    have hxj : x ^ (j + 1) ≤ x ^ r := Nat.pow_le_pow_right hx1 hj
    refine fuel_seq (fuel_set_eq (kredStep (kredStep^[j] (kredStart F n r x)) 4) rfl ?_)
      (fuel_seq (fuel_set_eq (kredStep (kredStep^[j] (kredStart F n r x)) 0) rfl ?_)
        (fuel_set_eq (kredStep (kredStep^[j] (kredStart F n r x)) 5) rfl ?_))
    · rw [h4']
      exact lt_of_lt_of_le (sum_digits_lt _ hdig (j + 1)) (le_trans hxj hxr.le)
    · rw [(kredStep_regs _).1, h0, h3, Nat.div_div_eq_div_mul]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hF
    · rw [h5']; exact lt_of_le_of_lt hxj hxr
  · show (kredStep^[kredStart F n r x 2] (kredStart F n r x)) 4 < 2 ^ S
    rw [s2, (kredStep_iter F n r x r).2.2.2.2.2]
    exact lt_of_lt_of_le (sum_digits_lt _ hdig r) hxr.le

theorem fold_lt {P Q xr : ℕ} (hP : P < xr) (hQ : Q < xr) : P * Q % xr + P * Q / xr < 2 * xr := by
  have h1 : P * Q % xr < xr := Nat.mod_lt _ (by omega)
  have h2 : P * Q / xr < xr := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.mul_lt_mul'' hP hQ
  omega

theorem kmulProg_fuel {K S P Q n r x : ℕ} (hn : 1 ≤ n) (hnx : n ≤ x) (hr : r ≤ K)
    (hP : P < x ^ r) (hQ : Q < x ^ r) (hxr : 2 * x ^ r < 2 ^ S) (hx : x < 2 ^ S)
    (hrS : r < 2 ^ S) :
    Fuel K S kmulProg (Store.ofList [P, Q, n, r, x, x ^ r]) := by
  have hf := fold_lt hP hQ
  refine fuel_call ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp only [foldExpr, Expr.val, Store.ofList, List.getD_cons_succ, List.getD_cons_zero] <;>
      omega
  · simp only [List.map_cons, List.map_nil, foldExpr, Expr.val, Store.ofList,
      List.getD_cons_succ, List.getD_cons_zero]
    exact kredProg_fuel hn hnx hr (by omega) (by omega) hx

/-- A reduced polynomial evaluates below `x^r` when `n ≤ x`. -/
theorem Red.eval_lt {n r x : ℕ} {g : ℕ[X]} (hg : Red n r g) (hnx : n ≤ x) : g.eval x < x ^ r :=
  Uniform.eval_lt (fun i ↦ lt_of_lt_of_le (hg.1 i) hnx) r hg.2

theorem run_set_ne {i k : ℕ} (h : i ≠ k) (e : Expr) (σ : Store) :
    ((Prog.set k e).run σ).1 i = σ i := Function.update_of_ne h _ _

theorem run_call_ne {i k : ℕ} (h : i ≠ k) (P : Prog) (args : List Expr) (σ : Store) :
    ((Prog.call P args k).run σ).1 i = σ i := Function.update_of_ne h _ _

theorem le_of_sq_lt {r n x : ℕ} (hr : 1 ≤ r) (hx : (r * n) ^ 2 < x) : n ≤ x := by
  have h1 : n ≤ r * n := Nat.le_mul_of_pos_left n hr
  have h2 : r * n ≤ (r * n) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

theorem kpowProg_fuel {K S n r x e : ℕ} {b₀ : ℕ[X]} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hx : (r * n) ^ 2 < x) (hb : Red n r b₀) (hrK : r ≤ K) (heK : e.size ≤ K)
    (hxr : 2 * x ^ r < 2 ^ S) (hxS : x < 2 ^ S) (hrS : r < 2 ^ S) (he : e < 2 ^ S) :
    Fuel K S kpowProg (Store.ofList [b₀.eval x, e, n, r, x, x ^ r]) := by
  have hnx : n ≤ x := le_of_sq_lt hr hx
  have hx1 : 1 < x ^ r := Nat.one_lt_pow (by omega) (by omega)
  obtain ⟨hs, -, -, -⟩ := kpowStart_regs (b₀.eval x) e n r x
  have hbx := hb.eval_lt hnx
  refine fuel_init_loop (f := kpowStep) (τ := kpowStart (b₀.eval x) e n r x) (fun _ ↦ rfl) rfl
    ?_ ?_ ?_ ?_
  · refine fuel_seq (fuel_set_eq 1 rfl (by omega)) (fuel_seq (fuel_set_eq (b₀.eval x)
      (by simp [Expr.val, Store.ofList]) (by omega)) (fuel_set_eq e
      (by simp [Expr.val, Store.ofList]) he))
  · show (kpowStart (b₀.eval x) e n r x 1).size ≤ K
    rw [hs 1 (by omega)]; exact heK
  · intro j _
    obtain ⟨h0, h1, h2, h3, h4, h5, h8, g, k, hg, hk, h6, h7, -⟩ :=
      kpowStep_iter (e := e) hn hr hx hb j
    set σ := kpowStep^[j] (kpowStart (b₀.eval x) e n r x)
    have hgx := hg.eval_lt hnx
    have hkx := hk.eval_lt hnx
    have hm : ((Prog.set 9 (.add (.mul (.mod (.reg 8) (.lit 2)) (.reg 7))
        (.sub (.lit 1) (.mod (.reg 8) (.lit 2))))).run σ).1 9 < x ^ r := by
      show σ 8 % 2 * σ 7 + (1 - σ 8 % 2) < x ^ r
      rcases Nat.mod_two_eq_zero_or_one (σ 8) with hb' | hb' <;> rw [hb'] <;> omega
    refine fuel_seq (fuel_set_of (lt_of_lt_of_le hm (by omega))) (fuel_seq (fuel_call ?_ ?_)
      (fuel_seq (fuel_call ?_ ?_) (fuel_set_eq (kpowStep σ 8) rfl ?_)))
    · intro e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [Expr.val, run_set_ne] <;> omega
    · simp (disch := decide) only [List.map_cons, List.map_nil, Expr.val, run_set_ne, h6, h2,
        h3, h4, h5]
      exact kmulProg_fuel (by omega) hnx hrK hgx hm hxr hxS hrS
    · intro e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [Expr.val, run_set_ne, run_call_ne] <;> omega
    · simp (disch := decide) only [List.map_cons, List.map_nil, Expr.val, run_set_ne,
        run_call_ne, h7, h2, h3, h4, h5]
      exact kmulProg_fuel (by omega) hnx hrK hkx hkx hxr hxS hrS
    · rw [(kpowStep_regs σ).2.1, h8]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) he)
  · show (kpowStep^[(kpowStart (b₀.eval x) e n r x 1).size] _) 6 < 2 ^ S
    obtain ⟨-, -, -, -, -, -, -, g, -, hg, -, h6, -, -⟩ :=
      kpowStep_iter (e := e) hn hr hx hb (kpowStart (b₀.eval x) e n r x 1).size
    rw [h6]; have := hg.eval_lt hnx; omega

end Uniform

end
