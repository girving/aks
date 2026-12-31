module
/-
  # The Polynomial Identities as a Program

  `polyCheckProg`: on inputs `n, r` (`n, r ≥ 2`), `1` iff `PolyId n r a` for all `1 ≤ a ≤ r`
  (`polyCheckProg_eval`), the last step of Agrawal, Kayal, Saxena, *PRIMES is in P* (2004).
  Polynomials are numbers by Kronecker substitution at `x = 2^B`, `B = 2 (size r + size n)`,
  so `x > (r n)^2` (`AKSKron.lean`, `AKSRing.lean`). For each `a`, `(X + a)^n` is computed
  by `kpowProg` from the reduced `X + a`, and compared with the reduced `X^(n mod r) + a`.
-/

public import AKS.Uniform.AKSPolyFuel

@[expose] public section

namespace Uniform

open Prog Polynomial Classical

/-! **One identity** -/

/-- The Kronecker exponent `B = 2 (size r + size n)`. -/
def pcB (n r : ℕ) : ℕ := 2 * (r.size + n.size)

/-- The Kronecker point `x = 2^B`. -/
def pcX (n r : ℕ) : ℕ := 2 ^ pcB n r

theorem sq_lt_pcX (n r : ℕ) : (r * n) ^ 2 < pcX n r := by
  have h : r * n < 2 ^ (r.size + n.size) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' (Nat.lt_size_self r) (Nat.lt_size_self n)
  calc (r * n) ^ 2 < (2 ^ (r.size + n.size)) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    _ = pcX n r := by rw [pcX, pcB, ← pow_mul, mul_comm]

/-- The reduced `(X + a)^n` as a number. -/
def tVal (n r x a : ℕ) : ℕ := kpowProg.eval [kred x r n (x + a), n, n, r, x, x ^ r]

/-- The reduced `X^(n mod r) + a` as a number. -/
def uVal (n r x a : ℕ) : ℕ := kred x r n (x ^ (n % r) + a)

theorem eval_X_pow_add_C (k a x : ℕ) : (X ^ k + C a : ℕ[X]).eval x = x ^ k + a := by
  rw [eval_add, eval_pow, eval_X, eval_C]

theorem toQ_redP_X_pow_add_C {n r k a : ℕ} (hk : k < r) :
    toQ n r (redP r n (X ^ k + C a)) = toQ n r (X ^ k + C a) := by
  rw [toQ_redP, lowP_eq_self (degLt_X_pow_add_C hk)]

theorem kred_X_add_C {n r x a : ℕ} (hax : a + 1 < x) :
    kred x r n (x + a) = (redP r n (X ^ 1 + C a)).eval x := by
  have e1 : x + a = (X ^ 1 + C a : ℕ[X]).eval x := by rw [eval_X_pow_add_C, pow_one]
  rw [e1, kred_eval (coeffLt_X_pow_add_C hax)]

theorem check_iff {n r x a : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) (hx : (r * n) ^ 2 < x) (ha : a ≤ r) :
    tVal n r x a = uVal n r x a ↔ PolyId n r a := by
  have hnx : n ≤ x := le_of_sq_lt (by omega) hx
  have hrn : r + 2 ≤ r * n := by
    have := Nat.mul_le_mul_left r hn; omega
  have hrn2 : r * n ≤ (r * n) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hax : a + 1 < x := by omega
  have c2 : CoeffLt x (X ^ (n % r) + C a) := coeffLt_X_pow_add_C hax
  have rb := red_redP (r := r) (n := n) (by omega) (X ^ 1 + C a)
  have ru := red_redP (r := r) (n := n) (by omega) (X ^ (n % r) + C a)
  obtain ⟨g, hg, hge, hgq⟩ :=
    kpowProg_spec (e := n) hn (by omega) hx rb
  have ht : tVal n r x a = g.eval x := by
    rw [tVal, kred_X_add_C hax, hge]
  have hu : uVal n r x a = (redP r n (X ^ (n % r) + C a)).eval x := by
    rw [uVal, ← eval_X_pow_add_C, kred_eval c2]
  have htq : toQ n r g = toQ n r (X + C a) ^ n := by
    rw [hgq, toQ_redP_X_pow_add_C (by omega), pow_one]
  rw [ht, hu, polyId_iff hn (by omega) hg ru htq (toQ_redP_X_pow_add_C (Nat.mod_lt _ (by omega)))]
  constructor
  · exact eq_of_eval_eq (fun i ↦ lt_of_lt_of_le (hg.1 i) hnx) (fun i ↦ lt_of_lt_of_le (ru.1 i) hnx)
  · intro h; rw [h]

/-! **The program** -/

/-- One pass for `a = reg 6`: `8 := (X + a)^n`, `9 := X^(n mod r) + a`, both reduced;
    `flag := flag · [8 = 9]`; `a := a + 1`. Registers: `0 = n`, `1 = r`, `3 = x`, `4 = x^r`,
    `5 = x^(n mod r)`, `6 = a`, `7 = flag`. -/
def pcBody : Prog :=
  .seq (.call kredProg [.add (.reg 3) (.reg 6), .reg 0, .reg 1, .reg 3] 8)
  (.seq (.call kpowProg [.reg 8, .reg 0, .reg 0, .reg 1, .reg 3, .reg 4] 8)
  (.seq (.call kredProg [.add (.reg 5) (.reg 6), .reg 0, .reg 1, .reg 3] 9)
  (.seq (.set 7 (.mul (.reg 7) (.eq (.reg 8) (.reg 9))))
  (.set 6 (.add (.reg 6) (.lit 1))))))

def pcInit : Prog :=
  .seq (.set 2 (.mul (.lit 2) (.add (.size (.reg 1)) (.size (.reg 0)))))
  (.seq (.call powProg [.lit 2, .reg 2] 3)
  (.seq (.call powProg [.reg 3, .reg 1] 4)
  (.seq (.call powProg [.reg 3, .mod (.reg 0) (.reg 1)] 5)
  (.seq (.set 6 (.lit 1)) (.set 7 (.lit 1))))))

/-- `1` iff the AKS identities hold for `1 ≤ a ≤ r`, for inputs `n, r`. -/
def polyCheckProg : Prog := .seq pcInit (.seq (.loop (.reg 1) pcBody) (.set 0 (.reg 7)))

def pcStep (σ : Store) : Store := (pcBody.run σ).1

def pcStart (n r : ℕ) : Store := (pcInit.run (Store.ofList [n, r])).1

theorem pcStart_regs (n r : ℕ) :
    pcStart n r 0 = n ∧ pcStart n r 1 = r ∧ pcStart n r 2 = pcB n r ∧
      pcStart n r 3 = pcX n r ∧ pcStart n r 4 = pcX n r ^ r ∧
      pcStart n r 5 = pcX n r ^ (n % r) ∧ pcStart n r 6 = 1 ∧ pcStart n r 7 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [pcStart, pcInit, Expr.val, Store.ofList, run_call', powProg_eval, pcX, pcB]

theorem pcStep_regs (σ : Store) :
    pcStep σ 0 = σ 0 ∧ pcStep σ 1 = σ 1 ∧ pcStep σ 3 = σ 3 ∧ pcStep σ 4 = σ 4 ∧
      pcStep σ 5 = σ 5 ∧ pcStep σ 6 = σ 6 + 1 ∧
      pcStep σ 7 = σ 7 * (if kpowProg.eval [kredProg.eval [σ 3 + σ 6, σ 0, σ 1, σ 3],
          σ 0, σ 0, σ 1, σ 3, σ 4] = kredProg.eval [σ 5 + σ 6, σ 0, σ 1, σ 3] then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [pcStep, pcBody, Expr.val, run_call']

/-- The state after `j` passes. -/
def PCInv (n r j : ℕ) (σ : Store) : Prop :=
  σ 0 = n ∧ σ 1 = r ∧ σ 3 = pcX n r ∧ σ 4 = pcX n r ^ r ∧ σ 5 = pcX n r ^ (n % r) ∧
    σ 6 = j + 1 ∧ σ 7 = if ∀ a, 1 ≤ a → a ≤ j → PolyId n r a then 1 else 0

theorem flag_and' {A B C : Prop} {_ : Decidable A} {_ : Decidable B} {_ : Decidable C}
    (h : C ↔ A ∧ B) :
    (if A then 1 else 0) * (if B then 1 else 0) = if C then 1 else 0 := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b, h]

theorem pcStep_inv {n r j : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) (hj : j < r) {σ : Store}
    (h : PCInv n r j σ) : PCInv n r (j + 1) (pcStep σ) := by
  obtain ⟨h0, h1, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨r0, r1, r3, r4, r5, r6, r7⟩ := pcStep_regs σ
  refine ⟨by rw [r0, h0], by rw [r1, h1], by rw [r3, h3], by rw [r4, h4], by rw [r5, h5],
    by rw [r6, h6], ?_⟩
  rw [r7, h0, h1, h3, h4, h5, h6, h7, kredProg_eval, kredProg_eval]
  refine flag_and' ((forall_le_succ_iff (fun a ↦ PolyId n r a) j).trans
    (and_congr Iff.rfl ?_))
  exact (check_iff hn hr (sq_lt_pcX n r) (by omega)).symm

theorem pcStep_iter {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    ∀ j, j ≤ r → PCInv n r j (pcStep^[j] (pcStart n r))
  | 0, _ => by
    obtain ⟨s0, s1, -, s3, s4, s5, s6, s7⟩ := pcStart_regs n r
    rw [Function.iterate_zero_apply]
    refine ⟨s0, s1, s3, s4, s5, s6, ?_⟩
    rw [s7, ite_eq_left_of_eq_true _ _ (eq_true (fun i h1 h2 ↦ absurd h2 (by omega)))]
  | j + 1, hj => by
    rw [Function.iterate_succ_apply']
    exact pcStep_inv hn hr (by omega) (pcStep_iter hn hr j (by omega))

theorem polyCheckProg_eval {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    polyCheckProg.eval [n, r] = if ∀ a, 1 ≤ a → a ≤ r → PolyId n r a then 1 else 0 := by
  rw [polyCheckProg, eval_init_loop (f := pcStep) (τ := pcStart n r) (fun _ ↦ rfl) 7 rfl]
  show (pcStep^[pcStart n r 1] (pcStart n r)) 7 = _
  rw [(pcStart_regs n r).2.1, (pcStep_iter hn hr r le_rfl).2.2.2.2.2.2]

end Uniform

end
