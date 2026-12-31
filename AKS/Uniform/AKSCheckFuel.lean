module
/-
  # The Polynomial Identities as a Program: Fuel

  `polyCheckProg_fuel`: every value of `polyCheckProg` on `n, r` stays below `2 x^r`, where
  `x = 2^B`, `B = 2 (size r + size n)`, so `S ≥ B r + 2` bits suffice; loops run at most
  `r + B` times.
-/

public import AKS.Uniform.AKSCheck

@[expose] public section

namespace Uniform

open Prog Polynomial Classical

theorem run_call_self (P : Prog) (args : List Expr) (k : ℕ) (σ : Store) :
    ((Prog.call P args k).run σ).1 k = P.eval (args.map (·.val σ)) := by
  rw [run_call']; exact Function.update_self _ _ _

/-- The sizes involved, for `n, r ≥ 2`. -/
theorem pc_bounds {n r S : ℕ} (hr : 2 ≤ r) (hS : pcB n r * r + 2 ≤ S) :
    2 * pcX n r ^ r < 2 ^ S ∧ pcX n r ≤ pcX n r ^ r ∧ pcB n r < pcX n r ∧ 1 ≤ pcX n r := by
  have hx1 : 1 ≤ pcX n r := Nat.one_le_two_pow
  refine ⟨?_, Nat.le_self_pow (by omega) _, Nat.lt_two_pow_self, hx1⟩
  rw [pcX, ← pow_mul, ← pow_succ']
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem pcB_eq (n r : ℕ) : 2 * (r.size + n.size) = pcB n r := rfl

theorem pcX_eq (n r : ℕ) : 2 ^ pcB n r = pcX n r := rfl

theorem flag_mul_le {a : ℕ} (ha : a ≤ 1) (c : Prop) [Decidable c] :
    a * (if c then 1 else 0) ≤ 1 := by
  split <;> omega

theorem polyCheckProg_fuel {K S n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) (hK : r + pcB n r ≤ K)
    (hS : pcB n r * r + 2 ≤ S) : Fuel K S polyCheckProg (Store.ofList [n, r]) := by
  obtain ⟨hxr, hxx, hBx, hx1⟩ := pc_bounds hr hS
  have hsq := sq_lt_pcX n r
  have hrn : r + 2 ≤ r * n := by have := Nat.mul_le_mul_left r hn; omega
  have hrn2 : r * n ≤ (r * n) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hnx : n ≤ pcX n r := le_of_sq_lt (by omega) hsq
  have hnS : n.size ≤ pcB n r := by rw [pcB]; omega
  have hS1 : 1 ≤ S := by omega
  have h4S : 4 ≤ 2 ^ S :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ S))
  have hxk : pcX n r ^ (n % r) ≤ pcX n r ^ r :=
    Nat.pow_le_pow_right hx1 (Nat.mod_lt _ (by omega)).le
  obtain ⟨s0, s1, -, -, -, -, -, -⟩ := pcStart_regs n r
  refine fuel_init_loop (f := pcStep) (τ := pcStart n r) (fun _ ↦ rfl) rfl ?_ ?_ ?_ ?_
  · refine fuel_seq (fuel_set_of ?_) (fuel_seq (fuel_call ?_ ?_) (fuel_seq (fuel_call ?_ ?_)
      (fuel_seq (fuel_call ?_ ?_) (fuel_seq (fuel_set_of ?_) (fuel_set_of ?_))))) <;>
      simp [Expr.val, Store.ofList, run_call', powProg_eval, pcB_eq, pcX_eq] <;>
      first
        | omega
        | exact ⟨by omega, by have := Nat.mod_lt n (by omega : 0 < r); omega⟩
        | exact powProg_fuel (by norm_num) (by omega) (by rw [pcX_eq]; omega)
        | exact powProg_fuel hx1 (by omega) (by omega)
        | exact powProg_fuel hx1 (by have := Nat.mod_lt n (by omega : 0 < r); omega) (by omega)
  · show pcStart n r 1 ≤ K
    rw [s1]; omega
  · intro j hj
    change j < pcStart n r 1 at hj
    rw [s1] at hj
    obtain ⟨h0, h1, h3, h4, h5, h6, h7⟩ := pcStep_iter hn hr j hj.le
    set σ := pcStep^[j] (pcStart n r)
    have hax : j + 1 + 1 < pcX n r := by omega
    obtain ⟨b, hb, hbe⟩ : ∃ b, Red n r b ∧ kredProg.eval [pcX n r + (j + 1), n, r, pcX n r] =
        b.eval (pcX n r) :=
      ⟨_, red_redP (by omega) _, by rw [kredProg_eval, kred_X_add_C hax]⟩
    have hbx := hb.eval_lt hnx
    have hf7 : σ 7 ≤ 1 := by rw [h7]; split <;> omega
    refine fuel_seq (fuel_call ?_ ?_) (fuel_seq (fuel_call ?_ ?_) (fuel_seq (fuel_call ?_ ?_)
      (fuel_seq (fuel_set_of ?_) (fuel_set_of ?_))))
    · intro e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl <;> simp only [Expr.val] <;> omega
    · simp only [List.map_cons, List.map_nil, Expr.val, h0, h1, h3, h6]
      exact kredProg_fuel (by omega) hnx (by omega) (by omega) (by omega) (by omega)
    · intro e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [Expr.val, run_call_ne, run_call_self, List.map_cons,
          List.map_nil, h0, h1, h3, h4, h6, hbe] <;> omega
    · simp (disch := decide) only [List.map_cons, List.map_nil, Expr.val, run_call_ne,
        run_call_self, h0, h1, h3, h4, h6, hbe]
      exact kpowProg_fuel hn (by omega) hsq hb (by omega) (by omega) hxr (by omega) (by omega)
        (by omega)
    · intro e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [Expr.val, run_call_ne, h0, h1, h3, h5, h6] <;> omega
    · simp (disch := decide) only [List.map_cons, List.map_nil, Expr.val, run_call_ne, h0, h1,
        h3, h5, h6]
      exact kredProg_fuel (by omega) hnx (by omega) (by omega) (by omega) (by omega)
    · simp (disch := decide) only [Expr.val, run_call_ne]
      exact lt_of_le_of_lt (flag_mul_le hf7 _) (by omega)
    · simp (disch := decide) only [Expr.val, run_call_ne, run_set_ne, h6]
      omega
  · show (pcStep^[pcStart n r 1] (pcStart n r)) 7 < 2 ^ S
    rw [s1, (pcStep_iter hn hr r le_rfl).2.2.2.2.2.2]
    exact ite_lt_two hS1

end Uniform

end
