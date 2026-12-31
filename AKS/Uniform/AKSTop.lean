module
/-
  # The AKS Primality Test as a Uniform Program

  `aksProg`: on input `n`, `1` iff `n` is prime, by the test of Agrawal, Kayal, Saxena,
  *PRIMES is in P*, Annals of Mathematics 160 (2004), in the variant of `docs/aks-primality.md`:
  for `n ≥ 2`, reject perfect powers (`perfPowProg`), find `r` (`findRProg`), reject small
  divisors (`smallDivProg`), and check the identities (`polyCheckProg`).

  `aksPrimality core : PrimalityProg` discharges the primality hypothesis of `NextPrime.lean`,
  given `core : AKSCore`, the main theorem of AKS (2004, Section 4), proved in `AKSCore.lean`
  (`aksCore`; `aksPrimalityProg`). The cost is `c (b + 1)^d` with `d = 5 · depth + 20`: loops run at most
  `K = 3 (s^5 + 7) + 2 s + 1` times and values stay below `2^S`, `S = O(s^10)`, `s = size n`
  (`cost_le_of_fuel'`).
-/

public import AKS.Uniform.AKSCheckFuel
public import AKS.Uniform.NextPrime

@[expose] public section

namespace Uniform

open Prog Classical

/-- For `n = reg 0 ≥ 2`: `1 = [PerfPow n]`, `2 = r`, `3 = [SmallDiv n r]`, `4 = [identities]`,
    and `0 := (1 − pp)(1 − sd) pc`. -/
def aksBody : Prog :=
  .seq (.call perfPowProg [.reg 0] 1)
  (.seq (.call findRProg [.reg 0] 2)
  (.seq (.call smallDivProg [.reg 0, .reg 2] 3)
  (.seq (.call polyCheckProg [.reg 0, .reg 2] 4)
  (.set 0 (.mul (.mul (.sub (.lit 1) (.reg 1)) (.sub (.lit 1) (.reg 3))) (.reg 4))))))

/-- The AKS primality test: `1` iff the input is prime (`aksProg_eval`). -/
def aksProg : Prog := .ite (.lt (.lit 1) (.reg 0)) aksBody (.set 0 (.lit 0))

theorem aksBody_val (σ : Store) :
    (aksBody.run σ).1 0 = (1 - perfPowProg.eval [σ 0]) *
      (1 - smallDivProg.eval [σ 0, findR (σ 0)]) * polyCheckProg.eval [σ 0, findR (σ 0)] := by
  simp [aksBody, run_call', Expr.val, findR]

theorem flag3 (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] :
    (1 - if A then 1 else 0) * (1 - if B then 1 else 0) * (if C then 1 else 0) =
      if ¬A ∧ ¬B ∧ C then 1 else 0 := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp [a, b, c]

theorem aksProg_eval (core : AKSCore) (n : ℕ) : aksProg.eval [n] = if n.Prime then 1 else 0 := by
  have h0 : Store.ofList [n] 0 = n := rfl
  unfold Prog.eval aksProg
  rw [run_ite]
  by_cases hn : 2 ≤ n
  · have hc : (Expr.lt (.lit 1) (.reg 0)).val (Store.ofList [n]) ≠ 0 := by
      simp only [Expr.val, h0]; split <;> omega
    simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]
    obtain ⟨hr2, -, hro⟩ := findR_spec n
    rw [aksBody_val, h0, perfPowProg_eval, smallDivProg_eval, polyCheckProg_eval hn hr2, flag3]
    exact ite_iff (aks_correct core hn hr2 (hro hn)).symm 1 0
  · have hc : (Expr.lt (.lit 1) (.reg 0)).val (Store.ofList [n]) = 0 := by
      simp only [Expr.val, h0]; split <;> omega
    have hp : ¬n.Prime := fun hp ↦ hn hp.two_le
    simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte, run_set, hp]
    exact Function.update_self _ _ _

/-! **Cost** -/

/-- Loop counts are at most `aksK n`. -/
def aksK (n : ℕ) : ℕ := 3 * aksR n + 2 * n.size + 1

/-- Values stay below `2 ^ aksS n`. -/
def aksS (n : ℕ) : ℕ := 2 * (aksR n + n.size) * aksR n + 6 * n.size + 4 + aksProg.maxLit

theorem size_le_aksR (n : ℕ) : n.size + 1 ≤ aksR n := by
  have : n.size ≤ n.size ^ 5 := Nat.le_self_pow (by norm_num) _
  rw [aksR]; omega

theorem pcB_le (n r : ℕ) : pcB n r ≤ 2 * (r + n.size) := by
  have : r.size ≤ r := Nat.size_le.mpr (Nat.lt_two_pow_self)
  rw [pcB]; omega

theorem aksProg_fuel (n : ℕ) : Fuel (aksK n) (aksS n) aksProg (Store.ofList [n]) := by
  have h0 : Store.ofList [n] 0 = n := rfl
  have hR := size_le_aksR n
  have hnS : n < 2 ^ aksS n :=
    lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by norm_num) (by rw [aksS]; omega))
  have h4 : 4 ≤ 2 ^ aksS n :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by rw [aksS]; omega : 2 ≤ aksS n))
  refine fuel_ite (fun hc ↦ ?_) (fun _ ↦ fuel_set_of (by simp only [Expr.val]; omega))
  have hn : 2 ≤ n := by
    simp only [Expr.val, h0] at hc; split at hc <;> omega
  obtain ⟨hr2, hrR, -⟩ := findR_spec n
  have hfr : findRProg.eval [n] = findR n := rfl
  have hRS : 2 * (aksR n + n.size) * aksR n + 6 * n.size + 4 ≤ aksS n := by rw [aksS]; omega
  have hRR : aksR n ≤ 2 * (aksR n + n.size) * aksR n :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hSS := Nat.lt_two_pow_self (n := aksS n)
  have hrK : findR n ≤ aksK n := by rw [aksK]; omega
  have hpK : findR n + pcB n (findR n) ≤ aksK n := by
    have := pcB_le n (findR n); rw [aksK]; omega
  have hpS : pcB n (findR n) * findR n + 2 ≤ aksS n := by
    have h1 : pcB n (findR n) * findR n ≤ 2 * (aksR n + n.size) * aksR n :=
      Nat.mul_le_mul (le_trans (pcB_le n _) (by omega)) hrR
    omega
  refine fuel_seq (fuel_call ?_ ?_) (fuel_seq (fuel_call ?_ ?_) (fuel_seq (fuel_call ?_ ?_)
    (fuel_seq (fuel_call ?_ ?_) (fuel_set_of ?_)))) <;>
    simp (disch := decide) only [Expr.val, run_call_ne, run_call_self, List.map_cons,
      List.map_nil, h0, hfr, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
  · exact hnS
  · exact perfPowProg_fuel (by rw [aksK]; omega) (by omega)
  · exact hnS
  · exact findRProg_fuel (by rw [aksK]; omega) (by omega)
  · exact ⟨hnS, by omega⟩
  · exact smallDivProg_fuel hrK (by omega)
  · exact ⟨hnS, by omega⟩
  · exact polyCheckProg_fuel hn hr2 hpK hpS
  · rw [perfPowProg_eval, smallDivProg_eval, polyCheckProg_eval hn hr2, flag3]
    exact ite_lt_two (by omega)

theorem aksK_le (n : ℕ) : aksK n + 1 ≤ 30 * (n.size + 1) ^ 5 := by
  have h1 : n.size ^ 5 ≤ (n.size + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : n.size + 1 ≤ (n.size + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  rw [aksK, aksR]; omega

theorem aksS_le (n : ℕ) :
    aksS n ≤ (154 + aksProg.maxLit) * ((n.size + 1) ^ 5 * (n.size + 1) ^ 5) := by
  set T := (n.size + 1) ^ 5
  have h1 : n.size ^ 5 ≤ T := Nat.pow_le_pow_left (by omega) 5
  have h2 : n.size + 1 ≤ T := Nat.le_self_pow (by norm_num) _
  have hR : aksR n ≤ 8 * T := by rw [aksR]; omega
  have hRs : aksR n + n.size ≤ 9 * T := by rw [aksR]; omega
  have h3 : 2 * (aksR n + n.size) * aksR n ≤ 2 * (9 * T) * (8 * T) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hRs) hR
  have h4 : 2 * (9 * T) * (8 * T) = 144 * (T * T) := by ring
  have h5 : T ≤ T * T := Nat.le_mul_self T
  have h6 : aksProg.maxLit ≤ aksProg.maxLit * (T * T) := Nat.le_mul_of_pos_right _ (by omega)
  have h7 : (154 + aksProg.maxLit) * (T * T) = 154 * (T * T) + aksProg.maxLit * (T * T) := by
    ring
  rw [aksS, h7]; omega

/-- The constant of the cost bound. -/
def aksC : ℕ :=
  wtC aksProg * 30 ^ depth aksProg * ((154 + aksProg.maxLit) * maxNodes aksProg + 1) ^ 2

/-- The degree of the cost bound. -/
def aksD : ℕ := 5 * depth aksProg + 20

theorem aksProg_cost (n : ℕ) : aksProg.cost [n] ≤ aksC * (n.size + 1) ^ aksD := by
  set T := (n.size + 1) ^ 5
  have hS : n.size + 1 ≤ aksS n := by have := size_le_aksR n; rw [aksS]; nlinarith
  have hSS := Nat.lt_two_pow_self (n := aksS n)
  have hnS : n < 2 ^ aksS n :=
    lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hl : aksProg.maxLit < 2 ^ aksS n := lt_of_le_of_lt (by rw [aksS]; omega) hSS
  have h := cost_le_of_fuel' (by omega) aksProg [n] (by simpa using hnS) hl (aksProg_fuel n)
  have hT : 1 ≤ T * T := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hSN : aksS n * maxNodes aksProg + 1 ≤
      ((154 + aksProg.maxLit) * maxNodes aksProg + 1) * (T * T) := by
    have : aksS n * maxNodes aksProg ≤
        (154 + aksProg.maxLit) * (T * T) * maxNodes aksProg :=
      Nat.mul_le_mul_right (maxNodes aksProg) (aksS_le n)
    have e : ((154 + aksProg.maxLit) * maxNodes aksProg + 1) * (T * T) =
        (154 + aksProg.maxLit) * (T * T) * maxNodes aksProg + T * T := by ring
    omega
  calc aksProg.cost [n]
      ≤ wtC aksProg * (aksK n + 1) ^ depth aksProg * (aksS n * maxNodes aksProg + 1) ^ 2 := h
    _ ≤ wtC aksProg * (30 * T) ^ depth aksProg *
          (((154 + aksProg.maxLit) * maxNodes aksProg + 1) * (T * T)) ^ 2 := by
        gcongr
        exact aksK_le n
    _ = aksC * (n.size + 1) ^ aksD := by
        have e1 : (30 * T) ^ depth aksProg =
            30 ^ depth aksProg * (n.size + 1) ^ (5 * depth aksProg) := by
          rw [mul_pow, ← pow_mul]
        have e2 : T * T = (n.size + 1) ^ 10 := by rw [← pow_add]
        rw [e1, e2, aksC, aksD, pow_add, mul_pow, ← pow_mul]
        generalize (n.size + 1) ^ (5 * depth aksProg) = u
        generalize 30 ^ depth aksProg = v
        ring

/-- The AKS test as a `PrimalityProg`, given the main theorem of AKS (2004) as `AKSCore`. -/
def aksPrimality (core : AKSCore) : PrimalityProg where
  prog := aksProg
  c := aksC
  d := aksD
  eval_eq := aksProg_eval core
  cost_le := aksProg_cost

end Uniform

end
