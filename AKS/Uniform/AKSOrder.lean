module
/-
  # Order Search and Small Divisors

  `ordOkProg`: on inputs `n, c` (`c ≥ 1`), `1` iff `n^i mod c ≠ 1` for `1 ≤ i ≤ size(n)²`
  (`OrdOK n c`). `findRProg`: on input `n`, the last `c ∈ [2, size(n)^5 + 7]` with `OrdOK n c`,
  or `size(n)^5 + 7` if there is none (`findR`); by `exists_ordOK` there is one for `n ≥ 2`.
  `smallDivProg`: on inputs `n, r`, `1` iff some `a ∈ [2, r]`, `a < n`, divides `n`.
-/

public import AKS.Uniform.AKSPerfPow

@[expose] public section

namespace Uniform

open Prog Classical

theorem forall_le_succ_iff (P : ℕ → Prop) (j : ℕ) :
    (∀ i, 1 ≤ i → i ≤ j + 1 → P i) ↔ (∀ i, 1 ≤ i → i ≤ j → P i) ∧ P (j + 1) := by
  constructor
  · intro h; exact ⟨fun i h1 h2 ↦ h i h1 (by omega), h _ (by omega) le_rfl⟩
  · rintro ⟨h, h'⟩ i h1 h2
    rcases Nat.lt_or_ge i (j + 1) with hi | hi
    · exact h i h1 (by omega)
    · rwa [show i = j + 1 by omega]

theorem flag_and {A B C : Prop} {_ : Decidable A} {_ : Decidable B} {_ : Decidable C}
    (h : C ↔ A ∧ ¬B) :
    (if A then 1 else 0) * (1 - if B then 1 else 0) = if C then 1 else 0 := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b, h]

theorem ite_iff {A B : Prop} {_ : Decidable A} {_ : Decidable B} (h : A ↔ B) (x y : ℕ) :
    (if A then x else y) = if B then x else y := by
  by_cases a : A
  · simp [a, h.mp a]
  · simp [a, show ¬B from fun b ↦ a (h.mpr b)]

theorem fuel_set_eq {K S i : ℕ} {e : Expr} {σ : Store} (v : ℕ) (hv : e.val σ = v)
    (h : v < 2 ^ S) : Fuel K S (.set i e) σ := by
  show e.val σ < 2 ^ S
  rw [hv]; exact h

theorem ite_lt_two {A : Prop} {_ : Decidable A} {S : ℕ} (hS : 1 ≤ S) :
    (if A then 1 else 0) < 2 ^ S := by
  have : 2 ≤ 2 ^ S := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hS)
  split <;> omega

/-! **The order condition** -/

/-- One pass: `y := y n mod c`, `flag := flag · [y ≠ 1]`. Registers: `0 = n`, `1 = c`,
    `2 = y`, `3 = flag`. -/
def ordBody : Prog :=
  .seq (.set 2 (.mod (.mul (.reg 2) (.reg 0)) (.reg 1)))
    (.set 3 (.mul (.reg 3) (.sub (.lit 1) (.eq (.reg 2) (.lit 1)))))

def ordInit : Prog := .seq (.set 2 (.mod (.lit 1) (.reg 1))) (.set 3 (.lit 1))

/-- `1` iff `OrdOK n c`, for inputs `n, c`. -/
def ordOkProg : Prog :=
  .seq ordInit (.seq (.loop (.mul (.size (.reg 0)) (.size (.reg 0))) ordBody) (.set 0 (.reg 3)))

def ordStep (σ : Store) : Store := (ordBody.run σ).1

def ordStart (n c : ℕ) : Store := (ordInit.run (Store.ofList [n, c])).1

theorem ordStart_regs (n c : ℕ) :
    ordStart n c 0 = n ∧ ordStart n c 1 = c ∧ ordStart n c 2 = 1 % c ∧ ordStart n c 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ordStart, ordInit, Expr.val, Store.ofList]

theorem ordStep_regs (σ : Store) :
    ordStep σ 0 = σ 0 ∧ ordStep σ 1 = σ 1 ∧ ordStep σ 2 = σ 2 * σ 0 % σ 1 ∧
      ordStep σ 3 = σ 3 * (1 - if σ 2 * σ 0 % σ 1 = 1 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ordStep, ordBody, Expr.val]

def OrdInv (n c j : ℕ) (σ : Store) : Prop :=
  σ 0 = n ∧ σ 1 = c ∧ σ 2 = n ^ j % c ∧
    σ 3 = if ∀ i, 1 ≤ i → i ≤ j → n ^ i % c ≠ 1 then 1 else 0

theorem ordStep_inv {n c j : ℕ} {σ : Store} (h : OrdInv n c j σ) :
    OrdInv n c (j + 1) (ordStep σ) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨r0, r1, r2, r3⟩ := ordStep_regs σ
  have e : n ^ j % c * n % c = n ^ (j + 1) % c := by rw [Nat.mod_mul_mod, pow_succ]
  refine ⟨by rw [r0, h0], by rw [r1, h1], by rw [r2, h0, h1, h2, e], ?_⟩
  rw [r3, h0, h1, h2, h3, e]
  exact flag_and (forall_le_succ_iff (fun i ↦ n ^ i % c ≠ 1) j)

theorem ordStep_iter (n c : ℕ) : ∀ j, OrdInv n c j (ordStep^[j] (ordStart n c))
  | 0 => by
    obtain ⟨r0, r1, r2, r3⟩ := ordStart_regs n c
    rw [Function.iterate_zero_apply]
    refine ⟨r0, r1, by rw [r2, pow_zero], ?_⟩
    rw [r3, ite_eq_left_of_eq_true _ _ (eq_true (fun i h1 h2 ↦ absurd h2 (by omega)))]
  | j + 1 => by rw [Function.iterate_succ_apply']; exact ordStep_inv (ordStep_iter n c j)

theorem ordOkProg_eval (n c : ℕ) : ordOkProg.eval [n, c] = if OrdOK n c then 1 else 0 := by
  rw [ordOkProg, eval_init_loop (f := ordStep) (τ := ordStart n c) (fun _ ↦ rfl) 3 rfl]
  show (ordStep^[(ordStart n c 0).size * (ordStart n c 0).size] (ordStart n c)) 3 = _
  rw [(ordStart_regs n c).1, (ordStep_iter n c _).2.2.2, ← sq]
  exact ite_iff Iff.rfl 1 0

theorem ordOkProg_fuel {K S n c : ℕ} (hc : 1 ≤ c) (hK : n.size ^ 2 ≤ K) (hcS : c < 2 ^ S) :
    Fuel K S ordOkProg (Store.ofList [n, c]) := by
  have hS : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · subst h; simp at hcS; omega
    · exact h
  obtain ⟨s0, -, -, -⟩ := ordStart_regs n c
  refine fuel_init_loop (f := ordStep) (τ := ordStart n c) (fun _ ↦ rfl) rfl ?_ ?_ ?_ ?_
  · refine fuel_seq (fuel_set_of ?_) (fuel_set_of ?_) <;>
      simp [Expr.val, Store.ofList] <;> [exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega); omega]
  · show (ordStart n c 0).size * (ordStart n c 0).size ≤ K
    rw [s0, ← sq]; exact hK
  · intro j _
    obtain ⟨-, h1, -, -⟩ := ordStep_iter n c j
    obtain ⟨-, -, -, h3⟩ := ordStep_iter n c (j + 1)
    rw [Function.iterate_succ_apply'] at h3
    refine fuel_seq (fuel_set_of ?_) (fuel_set_eq (ordStep (ordStep^[j] (ordStart n c)) 3) rfl
      (by rw [h3]; exact ite_lt_two hS))
    show _ % (ordStep^[j] (ordStart n c)) 1 < _
    rw [h1]; exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hcS.le
  · show (ordStep^[_] (ordStart n c)) 3 < 2 ^ S
    rw [(ordStep_iter n c _).2.2.2]; exact ite_lt_two hS

/-! **Finding `r`** -/

/-- `size(n)^5 + 7` from register `0`. -/
def rExpr : Expr :=
  .add (.mul (.size (.reg 0)) (.mul (.size (.reg 0)) (.mul (.size (.reg 0))
    (.mul (.size (.reg 0)) (.size (.reg 0)))))) (.lit 7)

theorem rExpr_val (σ : Store) : rExpr.val σ = aksR (σ 0) := by
  simp only [rExpr, Expr.val, aksR]; ring

/-- One pass: `ok := OrdOK n c`; `r := c` if `ok`; `c := c + 1`. Registers: `0 = n`, `1 = c`,
    `2 = r`, `3 = ok`. -/
def frBody : Prog :=
  .seq (.call ordOkProg [.reg 0, .reg 1] 3)
  (.seq (.set 2 (.add (.mul (.reg 3) (.reg 1)) (.mul (.sub (.lit 1) (.reg 3)) (.reg 2))))
  (.set 1 (.add (.reg 1) (.lit 1))))

def frInit : Prog := .seq (.set 1 (.lit 2)) (.set 2 rExpr)

/-- A suitable `r` for input `n`. -/
def findRProg : Prog := .seq frInit (.seq (.loop (.sub rExpr (.lit 1)) frBody) (.set 0 (.reg 2)))

def frStep (σ : Store) : Store := (frBody.run σ).1

def frStart (n : ℕ) : Store := (frInit.run (Store.ofList [n])).1

theorem frStart_regs (n : ℕ) : frStart n 0 = n ∧ frStart n 1 = 2 ∧ frStart n 2 = aksR n := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [frStart, frInit, Expr.val, rExpr_val, Store.ofList]

theorem frStep_regs (σ : Store) :
    frStep σ 0 = σ 0 ∧ frStep σ 1 = σ 1 + 1 ∧
      frStep σ 2 = if OrdOK (σ 0) (σ 1) then σ 1 else σ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [frStep, frBody, Expr.val, run_call']
  · simp [frStep, frBody, Expr.val, run_call']
  · by_cases h : OrdOK (σ 0) (σ 1) <;>
      simp [frStep, frBody, Expr.val, run_call', ordOkProg_eval, h]

def FRInv (n j : ℕ) (σ : Store) : Prop :=
  σ 0 = n ∧ σ 1 = 2 + j ∧ 2 ≤ σ 2 ∧ σ 2 ≤ aksR n ∧
    ((∃ c, 2 ≤ c ∧ c < 2 + j ∧ OrdOK n c) → OrdOK n (σ 2))

theorem frStep_inv {n j : ℕ} (hj : j < aksR n - 1) {σ : Store} (h : FRInv n j σ) :
    FRInv n (j + 1) (frStep σ) := by
  obtain ⟨h0, h1, h2, h2', h⟩ := h
  obtain ⟨r0, r1, r2⟩ := frStep_regs σ
  refine ⟨by rw [r0, h0], by rw [r1, h1]; omega, ?_⟩
  rw [r2, h0, h1]
  by_cases hk : OrdOK n (2 + j)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
    exact ⟨by omega, by omega, fun _ ↦ hk⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    refine ⟨h2, h2', fun ⟨c, hc1, hc2, hc⟩ ↦ h ⟨c, hc1, ?_, hc⟩⟩
    rcases Nat.lt_or_ge c (2 + j) with hlt | hge
    · exact hlt
    · exact absurd (show c = 2 + j by omega ▸ hc) hk

theorem frStep_iter (n : ℕ) : ∀ j, j ≤ aksR n - 1 → FRInv n j (frStep^[j] (frStart n))
  | 0, _ => by
    obtain ⟨s0, s1, s2⟩ := frStart_regs n
    rw [Function.iterate_zero_apply]
    exact ⟨s0, s1, by rw [s2]; unfold aksR; omega, by rw [s2],
      fun ⟨c, h1, h2, _⟩ ↦ absurd h2 (by omega)⟩
  | j + 1, hj => by
    rw [Function.iterate_succ_apply']
    exact frStep_inv (by omega) (frStep_iter n j (by omega))

theorem frCount (n : ℕ) : Expr.val (frStart n) (.sub rExpr (.lit 1)) = aksR n - 1 := by
  show rExpr.val (frStart n) - 1 = _
  rw [rExpr_val, (frStart_regs n).1]

/-- The `r` of the test. -/
def findR (n : ℕ) : ℕ := findRProg.eval [n]

theorem findR_eq (n : ℕ) : findR n = (frStep^[aksR n - 1] (frStart n)) 2 := by
  rw [findR, findRProg, eval_init_loop (f := frStep) (τ := frStart n) (fun _ ↦ rfl) 2 rfl, frCount]

theorem findR_spec (n : ℕ) : 2 ≤ findR n ∧ findR n ≤ aksR n ∧ (2 ≤ n → OrdOK n (findR n)) := by
  obtain ⟨-, -, h2, h2', h⟩ := frStep_iter n (aksR n - 1) le_rfl
  rw [findR_eq]
  refine ⟨h2, h2', fun hn ↦ h ?_⟩
  obtain ⟨r, hr1, hr2, hr⟩ := exists_ordOK hn
  exact ⟨r, hr1, by unfold aksR at *; omega, hr⟩

theorem aksR_lt (n : ℕ) : aksR n < 2 ^ (6 * n.size + 3) := by
  have h1 : n.size ^ 5 < 2 ^ (5 * n.size) := by
    rw [pow_mul']; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have h2 : 2 ^ (5 * n.size) * 8 ≤ 2 ^ (6 * n.size + 3) := by
    rw [show 6 * n.size + 3 = 5 * n.size + n.size + 3 by ring, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (by norm_num)
  unfold aksR; omega

theorem sq_le_aksR (n : ℕ) : n.size ^ 2 ≤ aksR n := by
  unfold aksR
  rcases Nat.eq_zero_or_pos n.size with h | h
  · rw [h]; omega
  · have := Nat.pow_le_pow_right h (show 2 ≤ 5 by omega); omega

theorem aksR_add_one_lt {n S : ℕ} (hS : 6 * n.size + 4 ≤ S) : aksR n + 1 < 2 ^ S := by
  have h1 := aksR_lt n
  have h2 : 2 ^ (6 * n.size + 3) * 2 ≤ 2 ^ S := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hS
  omega

theorem frBody_fuel {K S n j : ℕ} (hj : j < aksR n - 1) (hK : n.size ^ 2 ≤ K)
    (hS : 6 * n.size + 4 ≤ S) {σ : Store} (h : FRInv n j σ) : Fuel K S frBody σ := by
  obtain ⟨h0, h1, h2, h2', -⟩ := h
  have hR := aksR_add_one_lt hS
  have hn : n < 2 ^ S := lt_of_lt_of_le (Nat.lt_size_self n)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine fuel_seq (fuel_call ?_ ?_) (fuel_seq ?_ ?_)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only [Expr.val] <;> omega
  · simp only [List.map_cons, List.map_nil, Expr.val, h0, h1]
    exact ordOkProg_fuel (by omega) hK (by omega)
  · refine fuel_set_eq (frStep σ 2) rfl ?_
    rw [(frStep_regs σ).2.2]; split <;> omega
  · refine fuel_set_eq (frStep σ 1) rfl ?_
    rw [(frStep_regs σ).2.1]; omega

theorem findRProg_fuel {K S n : ℕ} (hK : aksR n ≤ K) (hS : 6 * n.size + 4 ≤ S) :
    Fuel K S findRProg (Store.ofList [n]) := by
  have hR : aksR n < 2 ^ S := lt_of_le_of_lt (Nat.le_succ _) (aksR_add_one_lt hS)
  refine fuel_init_loop (f := frStep) (τ := frStart n) (fun _ ↦ rfl) rfl ?_ ?_ ?_ ?_
  · refine fuel_seq (fuel_set_of ?_) (fuel_set_of ?_)
    · simp only [Expr.val]; unfold aksR at hR; omega
    · rw [rExpr_val]; simpa [Store.ofList] using hR
  · rw [frCount]; omega
  · intro j hj
    rw [frCount] at hj
    exact frBody_fuel hj (le_trans (sq_le_aksR n) hK) hS (frStep_iter n j hj.le)
  · show (frStep^[_] (frStart n)) 2 < 2 ^ S
    rw [frCount]
    exact lt_of_le_of_lt (frStep_iter n _ le_rfl).2.2.2.1 hR

/-! **Small divisors** -/

/-- One pass: `flag := flag ∨ (a < n ∧ n mod a = 0)`, `a := a + 1`. Registers: `0 = n`,
    `1 = r`, `2 = a`, `3 = flag`. -/
def sdBody : Prog :=
  .seq (.set 3 (.lt (.lit 0) (.add (.reg 3)
    (.mul (.lt (.reg 2) (.reg 0)) (.eq (.mod (.reg 0) (.reg 2)) (.lit 0))))))
  (.set 2 (.add (.reg 2) (.lit 1)))

def sdInit : Prog := .seq (.set 2 (.lit 2)) (.set 3 (.lit 0))

/-- `1` iff `SmallDiv n r`, for inputs `n, r`. -/
def smallDivProg : Prog :=
  .seq sdInit (.seq (.loop (.sub (.reg 1) (.lit 1)) sdBody) (.set 0 (.reg 3)))

def sdStep (σ : Store) : Store := (sdBody.run σ).1

def sdStart (n r : ℕ) : Store := (sdInit.run (Store.ofList [n, r])).1

theorem sdStart_regs (n r : ℕ) :
    sdStart n r 0 = n ∧ sdStart n r 1 = r ∧ sdStart n r 2 = 2 ∧ sdStart n r 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sdStart, sdInit, Expr.val, Store.ofList]

theorem sdStep_regs (σ : Store) :
    sdStep σ 0 = σ 0 ∧ sdStep σ 1 = σ 1 ∧ sdStep σ 2 = σ 2 + 1 ∧
      sdStep σ 3 = if 0 < σ 3 + (if σ 2 < σ 0 ∧ σ 2 ∣ σ 0 then 1 else 0) then 1 else 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sdStep, sdBody, Expr.val]
  · simp [sdStep, sdBody, Expr.val]
  · simp [sdStep, sdBody, Expr.val]
  · by_cases h2 : σ 2 ∣ σ 0
    · have hm : σ 0 % σ 2 = 0 := Nat.mod_eq_zero_of_dvd h2
      by_cases h1 : σ 2 < σ 0 <;> simp [sdStep, sdBody, Expr.val, h1, h2, hm]
    · have hm : σ 0 % σ 2 ≠ 0 := fun h ↦ h2 (Nat.dvd_of_mod_eq_zero h)
      by_cases h1 : σ 2 < σ 0 <;> simp [sdStep, sdBody, Expr.val, h1, h2, hm]

def SDInv (n r j : ℕ) (σ : Store) : Prop :=
  σ 0 = n ∧ σ 1 = r ∧ σ 2 = 2 + j ∧
    σ 3 = if ∃ a, 2 ≤ a ∧ a < 2 + j ∧ (a < n ∧ a ∣ n) then 1 else 0

theorem sdStep_inv {n r j : ℕ} {σ : Store} (h : SDInv n r j σ) : SDInv n r (j + 1) (sdStep σ) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨r0, r1, r2, r3⟩ := sdStep_regs σ
  refine ⟨by rw [r0, h0], by rw [r1, h1], by rw [r2, h2]; omega, ?_⟩
  rw [r3, h0, h2, h3]
  exact flag_step (exists_lt_succ_iff (fun a ↦ a < n ∧ a ∣ n) 2 j)

theorem sdStep_iter (n r : ℕ) : ∀ j, SDInv n r j (sdStep^[j] (sdStart n r))
  | 0 => by
    obtain ⟨s0, s1, s2, s3⟩ := sdStart_regs n r
    rw [Function.iterate_zero_apply]
    refine ⟨s0, s1, s2, ?_⟩
    rw [s3, ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨a, h1, h2, _⟩ ↦ absurd h2 (by omega)))]
  | j + 1 => by rw [Function.iterate_succ_apply']; exact sdStep_inv (sdStep_iter n r j)

theorem smallDivProg_eval (n r : ℕ) :
    smallDivProg.eval [n, r] = if SmallDiv n r then 1 else 0 := by
  rw [smallDivProg, eval_init_loop (f := sdStep) (τ := sdStart n r) (fun _ ↦ rfl) 3 rfl]
  show (sdStep^[sdStart n r 1 - 1] (sdStart n r)) 3 = _
  rw [(sdStart_regs n r).2.1, (sdStep_iter n r (r - 1)).2.2.2]
  refine ite_iff ⟨?_, ?_⟩ 1 0
  · rintro ⟨a, h1, h2, h3, h4⟩; exact ⟨a, h1, by omega, h3, h4⟩
  · rintro ⟨a, h1, h2, h3, h4⟩; exact ⟨a, h1, by omega, h3, h4⟩

theorem smallDivProg_fuel {K S n r : ℕ} (hK : r ≤ K) (hr : r + 2 < 2 ^ S) :
    Fuel K S smallDivProg (Store.ofList [n, r]) := by
  have hS : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · subst h; simp at hr
    · exact h
  have s1 := (sdStart_regs n r).2.1
  refine fuel_init_loop (f := sdStep) (τ := sdStart n r) (fun _ ↦ rfl) rfl ?_ ?_ ?_ ?_
  · exact fuel_seq (fuel_set_of (by simp only [Expr.val]; omega))
      (fuel_set_of (by simp only [Expr.val]; omega))
  · show sdStart n r 1 - 1 ≤ K
    rw [s1]; omega
  · intro j hj
    change j < sdStart n r 1 - 1 at hj
    rw [s1] at hj
    obtain ⟨-, -, h2, -⟩ := sdStep_iter n r j
    refine fuel_seq (fuel_set_of (lt_of_lt_of_le (lt_val_lt_two _ _ _)
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hS))))
      (fuel_set_eq (sdStep (sdStep^[j] (sdStart n r)) 2) rfl ?_)
    rw [(sdStep_regs _).2.2.1, h2]; omega
  · show (sdStep^[_] (sdStart n r)) 3 < 2 ^ S
    rw [(sdStep_iter n r _).2.2.2]; exact ite_lt_two hS

end Uniform

end
