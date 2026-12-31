module
/-
  # Polynomial Arithmetic Programs

  Polynomials mod `(X^r − 1, n)` as numbers by Kronecker substitution at `x = 2^B`
  (`AKSKron.lean`, `AKSRing.lean`):

  - `powProg`: `c^k` for inputs `c, k`.
  - `kredProg`: `kred x r n F` for inputs `F, n, r, x`: reduce the first `r` base-`x` digits
    mod `n`.
  - `kmulProg`: `kmul x r n P Q` for inputs `P, Q, n, r, x, x^r`: one product, the fold
    `Q mod x^r + Q div x^r`, and `kredProg`.
  - `kpowProg`: inputs `b, e, n, r, x, x^r`; for `b` a reduced polynomial `b₀(x)`, the result is a
    reduced `g(x)` with `g ≡ b₀^e` (`kpowProg_spec`), by square-and-multiply.
-/

public import AKS.Uniform.AKSRing
public import AKS.Uniform.Fuel

@[expose] public section

namespace Uniform

open Prog Polynomial

/-! **Powers** -/

def powBody' : Prog := .set 2 (.mul (.reg 2) (.reg 0))

/-- `c^k` for inputs `c, k`. -/
def powProg : Prog := .seq (.set 2 (.lit 1)) (.seq (.loop (.reg 1) powBody') (.set 0 (.reg 2)))

def powStep' (σ : Store) : Store := (powBody'.run σ).1

def powStart (c k : ℕ) : Store := ((Prog.set 2 (.lit 1)).run (Store.ofList [c, k])).1

theorem powStep'_iter (c k : ℕ) : ∀ j,
    (powStep'^[j] (powStart c k)) 0 = c ∧ (powStep'^[j] (powStart c k)) 2 = c ^ j
  | 0 => by simp [powStart, Expr.val, Store.ofList]
  | j + 1 => by
    obtain ⟨h0, h2⟩ := powStep'_iter c k j
    rw [Function.iterate_succ_apply']
    refine ⟨by simp [powStep', powBody', Expr.val, h0], ?_⟩
    simp [powStep', powBody', Expr.val, h0, h2, pow_succ]

theorem powStart_1 (c k : ℕ) : powStart c k 1 = k := by simp [powStart, Store.ofList]

theorem powProg_eval (c k : ℕ) : powProg.eval [c, k] = c ^ k := by
  rw [powProg, eval_init_loop (f := powStep') (τ := powStart c k) (fun _ ↦ rfl) 2 rfl]
  show (powStep'^[powStart c k 1] (powStart c k)) 2 = _
  rw [powStart_1, (powStep'_iter c k k).2]

theorem powProg_fuel {K S c k : ℕ} (hc : 1 ≤ c) (hk : k ≤ K) (h : c ^ k < 2 ^ S) :
    Fuel K S powProg (Store.ofList [c, k]) := by
  refine fuel_init_loop (f := powStep') (τ := powStart c k) (fun _ ↦ rfl) rfl ?_ ?_ ?_ ?_
  · show 1 < 2 ^ S
    exact lt_of_le_of_lt (Nat.one_le_pow _ _ (by omega)) h
  · show powStart c k 1 ≤ K
    rw [powStart_1]; exact hk
  · intro j hj
    change j < powStart c k 1 at hj
    rw [powStart_1] at hj
    show (powStep'^[j] (powStart c k)) 2 * (powStep'^[j] (powStart c k)) 0 < 2 ^ S
    rw [(powStep'_iter c k j).1, (powStep'_iter c k j).2, ← pow_succ]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right hc hj) h
  · show (powStep'^[powStart c k 1] (powStart c k)) 2 < 2 ^ S
    rw [powStart_1, (powStep'_iter c k k).2]; exact h

/-! **Reduction of digits** -/

/-- One pass: `out := out + (F mod x mod n) · pw`, `F := F / x`, `pw := pw · x`.
    Registers: `0 = F`, `1 = n`, `2 = r`, `3 = x`, `4 = out`, `5 = pw`. -/
def kredBody : Prog :=
  .seq (.set 4 (.add (.reg 4) (.mul (.mod (.mod (.reg 0) (.reg 3)) (.reg 1)) (.reg 5))))
  (.seq (.set 0 (.div (.reg 0) (.reg 3))) (.set 5 (.mul (.reg 5) (.reg 3))))

def kredInit : Prog := .seq (.set 4 (.lit 0)) (.set 5 (.lit 1))

/-- `kred x r n F` for inputs `F, n, r, x`. -/
def kredProg : Prog := .seq kredInit (.seq (.loop (.reg 2) kredBody) (.set 0 (.reg 4)))

def kredStep (σ : Store) : Store := (kredBody.run σ).1

def kredStart (F n r x : ℕ) : Store := (kredInit.run (Store.ofList [F, n, r, x])).1

theorem kredStep_regs (σ : Store) :
    kredStep σ 0 = σ 0 / σ 3 ∧ kredStep σ 1 = σ 1 ∧ kredStep σ 2 = σ 2 ∧ kredStep σ 3 = σ 3 ∧
      kredStep σ 4 = σ 4 + σ 0 % σ 3 % σ 1 * σ 5 ∧ kredStep σ 5 = σ 5 * σ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [kredStep, kredBody, Expr.val]

def KredInv (F n r x j : ℕ) (σ : Store) : Prop :=
  σ 0 = F / x ^ j ∧ σ 1 = n ∧ σ 2 = r ∧ σ 3 = x ∧ σ 5 = x ^ j ∧
    σ 4 = ∑ k ∈ Finset.range j, F / x ^ k % x % n * x ^ k

theorem kredStep_iter (F n r x : ℕ) : ∀ j, KredInv F n r x j (kredStep^[j] (kredStart F n r x))
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [kredStart, kredInit, Expr.val, Store.ofList]
  | j + 1 => by
    obtain ⟨h0, h1, h2, h3, h5, h4⟩ := kredStep_iter F n r x j
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := kredStep_regs (kredStep^[j] (kredStart F n r x))
    rw [Function.iterate_succ_apply']
    refine ⟨?_, by rw [r1, h1], by rw [r2, h2], by rw [r3, h3], ?_, ?_⟩
    · rw [r0, h0, h3, Nat.div_div_eq_div_mul, pow_succ]
    · rw [r5, h5, h3, pow_succ]
    · rw [r4, h4, h0, h3, h1, h5, Finset.sum_range_succ]

theorem kredProg_eval (F n r x : ℕ) : kredProg.eval [F, n, r, x] = kred x r n F := by
  rw [kredProg, eval_init_loop (f := kredStep) (τ := kredStart F n r x) (fun _ ↦ rfl) 4 rfl]
  show (kredStep^[kredStart F n r x 2] (kredStart F n r x)) 4 = _
  rw [show kredStart F n r x 2 = r by simp [kredStart, kredInit, Store.ofList],
    (kredStep_iter F n r x r).2.2.2.2.2, kred]

/-! **Multiplication** -/

/-- The fold of `P · Q`, from registers `0 = P`, `1 = Q`, `5 = x^r`. -/
def foldExpr : Expr :=
  .add (.mod (.mul (.reg 0) (.reg 1)) (.reg 5)) (.div (.mul (.reg 0) (.reg 1)) (.reg 5))

/-- `kmul x r n P Q` for inputs `P, Q, n, r, x, x^r`. -/
def kmulProg : Prog := .call kredProg [foldExpr, .reg 2, .reg 3, .reg 4] 0

theorem kmulProg_eval (P Q n r x : ℕ) : kmulProg.eval [P, Q, n, r, x, x ^ r] = kmul x r n P Q := by
  unfold Prog.eval kmulProg
  rw [run_call']
  dsimp only
  rw [Function.update_self]
  simp only [List.map_cons, List.map_nil, foldExpr, Expr.val, Store.ofList, List.getD_cons_succ,
    List.getD_cons_zero, kredProg_eval, kmul, kfold]

/-! **Powers of polynomials** -/

/-- One pass: `m := b` if the low bit of `e` is set, else `1`; `res := res · m`;
    `b := b · b`; `e := e / 2`. Registers: `0 = b₀`, `1 = e₀`, `2 = n`, `3 = r`, `4 = x`,
    `5 = x^r`, `6 = res`, `7 = b`, `8 = e`, `9 = m`. -/
def kpowBody : Prog :=
  .seq (.set 9 (.add (.mul (.mod (.reg 8) (.lit 2)) (.reg 7))
    (.sub (.lit 1) (.mod (.reg 8) (.lit 2)))))
  (.seq (.call kmulProg [.reg 6, .reg 9, .reg 2, .reg 3, .reg 4, .reg 5] 6)
  (.seq (.call kmulProg [.reg 7, .reg 7, .reg 2, .reg 3, .reg 4, .reg 5] 7)
  (.set 8 (.div (.reg 8) (.lit 2)))))

def kpowInit : Prog := .seq (.set 6 (.lit 1)) (.seq (.set 7 (.reg 0)) (.set 8 (.reg 1)))

/-- Square-and-multiply for inputs `b, e, n, r, x, x^r`. -/
def kpowProg : Prog := .seq kpowInit (.seq (.loop (.size (.reg 1)) kpowBody) (.set 0 (.reg 6)))

def kpowStep (σ : Store) : Store := (kpowBody.run σ).1

def kpowStart (b e n r x : ℕ) : Store := (kpowInit.run (Store.ofList [b, e, n, r, x, x ^ r])).1

theorem kpowStep_regs (σ : Store) :
    (∀ i, i < 6 → kpowStep σ i = σ i) ∧ kpowStep σ 8 = σ 8 / 2 ∧
      kpowStep σ 6 = kmulProg.eval [σ 6, if σ 8 % 2 = 1 then σ 7 else 1, σ 2, σ 3, σ 4, σ 5] ∧
      kpowStep σ 7 = kmulProg.eval [σ 7, σ 7, σ 2, σ 3, σ 4, σ 5] := by
  have hm : σ 8 % 2 * σ 7 + (1 - σ 8 % 2) = if σ 8 % 2 = 1 then σ 7 else 1 := by
    rcases Nat.mod_two_eq_zero_or_one (σ 8) with h | h <;> simp [h]
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · simp [kpowStep, kpowBody, Expr.val, run_call',
      show i ≠ 6 by omega, show i ≠ 7 by omega, show i ≠ 8 by omega, show i ≠ 9 by omega]
  · simp [kpowStep, kpowBody, Expr.val, run_call']
  · simp [kpowStep, kpowBody, Expr.val, run_call', hm]
  · simp [kpowStep, kpowBody, Expr.val, run_call']

/-- The invariant of square-and-multiply, for a reduced base `b₀`. -/
def KpowInv (b₀ : ℕ[X]) (e n r x j : ℕ) (σ : Store) : Prop :=
  σ 0 = b₀.eval x ∧ σ 1 = e ∧ σ 2 = n ∧ σ 3 = r ∧ σ 4 = x ∧ σ 5 = x ^ r ∧ σ 8 = e / 2 ^ j ∧
    ∃ g h : ℕ[X], Red n r g ∧ Red n r h ∧ σ 6 = g.eval x ∧ σ 7 = h.eval x ∧
      toQ n r g * toQ n r h ^ (e / 2 ^ j) = toQ n r b₀ ^ e

theorem red_one {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) : Red n r 1 :=
  ⟨fun i ↦ by rw [coeff_one]; split <;> omega,
    fun i hi ↦ by simp [coeff_one, show i ≠ 0 by omega]⟩

theorem kpowStep_inv {b₀ : ℕ[X]} {e n r x j : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hx : (r * n) ^ 2 < x) {σ : Store} (h : KpowInv b₀ e n r x j σ) :
    KpowInv b₀ e n r x (j + 1) (kpowStep σ) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h8, g, k, hg, hk, h6, h7, hq⟩ := h
  obtain ⟨rs, r8, r6, r7⟩ := kpowStep_regs σ
  set m : ℕ[X] := if σ 8 % 2 = 1 then k else 1
  have hm : Red n r m := by unfold m; split <;> [exact hk; exact red_one hn hr]
  have hmv : (if σ 8 % 2 = 1 then σ 7 else 1) = m.eval x := by
    unfold m; split <;> simp [h7]
  obtain ⟨e6, red6, q6⟩ := kmul_spec (x := x) (by omega) hr hx hg hm
  obtain ⟨e7, red7, q7⟩ := kmul_spec (x := x) (by omega) hr hx hk hk
  refine ⟨by rw [rs 0 (by omega), h0], by rw [rs 1 (by omega), h1], by rw [rs 2 (by omega), h2],
    by rw [rs 3 (by omega), h3], by rw [rs 4 (by omega), h4], by rw [rs 5 (by omega), h5],
    by rw [r8, h8, Nat.div_div_eq_div_mul, pow_succ], _, _, red6, red7, ?_, ?_, ?_⟩
  · rw [r6, hmv, h6, h2, h3, h4, h5, kmulProg_eval, e6]
  · rw [r7, h7, h2, h3, h4, h5, kmulProg_eval, e7]
  · have hM : toQ n r m = toQ n r k ^ (σ 8 % 2) := by
      unfold m
      rcases Nat.mod_two_eq_zero_or_one (σ 8) with hb | hb
      · simp [hb, toQ_def]
      · simp [hb]
    have hE : e / 2 ^ (j + 1) = σ 8 / 2 := by rw [h8, Nat.div_div_eq_div_mul, pow_succ]
    rw [hE, q6, q7, hM, ← hq, ← h8, mul_assoc, ← sq, ← pow_mul, ← pow_add, Nat.mod_add_div]

theorem kpowStart_regs (b e n r x : ℕ) :
    (∀ i, i < 6 → kpowStart b e n r x i = [b, e, n, r, x, x ^ r].getD i 0) ∧
      kpowStart b e n r x 6 = 1 ∧ kpowStart b e n r x 7 = b ∧ kpowStart b e n r x 8 = e := by
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · simp [kpowStart, kpowInit, Expr.val, Store.ofList, show i ≠ 6 by omega,
      show i ≠ 7 by omega, show i ≠ 8 by omega]
  all_goals simp [kpowStart, kpowInit, Expr.val, Store.ofList]

theorem kpowStep_iter {b₀ : ℕ[X]} {e n r x : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hx : (r * n) ^ 2 < x) (hb : Red n r b₀) :
    ∀ j, KpowInv b₀ e n r x j (kpowStep^[j] (kpowStart (b₀.eval x) e n r x))
  | 0 => by
    obtain ⟨hs, h6, h7, h8⟩ := kpowStart_regs (b₀.eval x) e n r x
    rw [Function.iterate_zero_apply]
    refine ⟨hs 0 (by omega), hs 1 (by omega), hs 2 (by omega), hs 3 (by omega), hs 4 (by omega),
      hs 5 (by omega), by rw [h8]; simp, 1, b₀, red_one hn hr, hb, by rw [h6]; simp, h7, ?_⟩
    simp [toQ_def]
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact kpowStep_inv hn hr hx (kpowStep_iter hn hr hx hb j)

/-- `kpowProg` raises a reduced polynomial to the power `e` mod `(X^r − 1, n)`. -/
theorem kpowProg_spec {b₀ : ℕ[X]} {e n r x : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hx : (r * n) ^ 2 < x) (hb : Red n r b₀) :
    ∃ g, Red n r g ∧ kpowProg.eval [b₀.eval x, e, n, r, x, x ^ r] = g.eval x ∧
      toQ n r g = toQ n r b₀ ^ e := by
  rw [kpowProg, eval_init_loop (f := kpowStep) (τ := kpowStart (b₀.eval x) e n r x)
    (fun _ ↦ rfl) 6 rfl]
  show ∃ g, _ ∧ (kpowStep^[(kpowStart (b₀.eval x) e n r x 1).size] _) 6 = _ ∧ _
  rw [(kpowStart_regs (b₀.eval x) e n r x).1 1 (by omega)]
  obtain ⟨-, -, -, -, -, -, h8, g, k, hg, -, h6, -, hq⟩ :=
    kpowStep_iter (e := e) hn hr hx hb e.size
  rw [Nat.div_eq_of_lt (Nat.lt_size_self e), pow_zero, mul_one] at hq
  exact ⟨g, hg, by simpa using h6, hq⟩

end Uniform

end
