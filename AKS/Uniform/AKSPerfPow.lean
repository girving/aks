module
/-
  # Perfect Powers

  `perfPowProg`: on input `n`, `1` if `n = m^b` for some `2 ≤ b ≤ size n` (`PerfPow n`), else
  `0`: for each `b`, take `m = ⌊n^{1/b}⌋` (`rootProg`) and test `min(m^b, n + 1) = n`.
-/

public import AKS.Uniform.AKSRoot
public import AKS.Uniform.AKSSpec

@[expose] public section

namespace Uniform

open Prog Classical

theorem exists_lt_succ_iff (P : ℕ → Prop) (lo j : ℕ) :
    (∃ b, lo ≤ b ∧ b < lo + (j + 1) ∧ P b) ↔ (∃ b, lo ≤ b ∧ b < lo + j ∧ P b) ∨ P (lo + j) := by
  constructor
  · rintro ⟨b, h1, h2, h⟩
    rcases Nat.lt_or_ge b (lo + j) with hb | hb
    · exact .inl ⟨b, h1, hb, h⟩
    · exact .inr (by rwa [show lo + j = b by omega])
  · rintro (⟨b, h1, h2, h⟩ | h)
    · exact ⟨b, h1, by omega, h⟩
    · exact ⟨lo + j, by omega, by omega, h⟩

theorem flag_step {A B C : Prop} {_ : Decidable A} {_ : Decidable B} {_ : Decidable C}
    (h : C ↔ A ∨ B) :
    (if 0 < (if A then 1 else 0) + (if B then 1 else 0) then 1 else 0) = if C then 1 else 0 := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b, h]

/-- One pass: `m := ⌊n^{1/b}⌋`, `cap := min(m^b, n + 1)`, `flag := flag ∨ cap = n`,
    `b := b + 1`. Registers: `0 = n`, `1 = b`, `2 = flag`, `3 = m`, `4 = cap`. -/
def ppBody : Prog :=
  .seq (.call rootProg [.reg 0, .reg 1] 3)
  (.seq (.call capPowProg [.reg 3, .reg 1, .add (.reg 0) (.lit 1)] 4)
  (.seq (.set 2 (.lt (.lit 0) (.add (.reg 2) (.eq (.reg 4) (.reg 0)))))
  (.set 1 (.add (.reg 1) (.lit 1)))))

/-- `1` if the input is a perfect power `m^b` with `2 ≤ b ≤ size n`. -/
def perfPowProg : Prog :=
  .seq (.set 1 (.lit 2)) (.seq (.set 2 (.lit 0))
  (.seq (.loop (.sub (.size (.reg 0)) (.lit 1)) ppBody) (.set 0 (.reg 2))))

def ppStep (σ : Store) : Store := (ppBody.run σ).1

/-- `b` is a hit: `⌊n^{1/b}⌋^b = n`. -/
def RootHit (n b : ℕ) : Prop := iroot n b ^ b = n

def PPInv (n j : ℕ) (σ : Store) : Prop :=
  σ 0 = n ∧ σ 1 = 2 + j ∧ σ 2 = if ∃ b, 2 ≤ b ∧ b < 2 + j ∧ RootHit n b then 1 else 0

theorem rootHit_iff (n b : ℕ) :
    min (rootProg.eval [n, b] ^ b) (n + 1) = n ↔ RootHit n b := by
  unfold RootHit iroot
  constructor
  · intro h
    rcases le_total (rootProg.eval [n, b] ^ b) (n + 1) with h' | h'
    · rwa [min_eq_left h'] at h
    · rw [min_eq_right h'] at h; omega
  · intro h; rw [h]; exact min_eq_left (by omega)

theorem ppStep_inv {n j : ℕ} {σ : Store} (h : PPInv n j σ) : PPInv n (j + 1) (ppStep σ) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hc := capPowProg_eval (c := iroot n (2 + j)) (b := 2 + j) (M := n + 1) (by omega)
  unfold PPInv ppStep ppBody iroot at *
  simp only [run_seq, run_call', run_set, List.map_cons, List.map_nil, Expr.val,
    Function.update_apply, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega,
    show (0 : ℕ) ≠ 3 by omega, show (0 : ℕ) ≠ 4 by omega, show (1 : ℕ) ≠ 2 by omega,
    show (1 : ℕ) ≠ 3 by omega, show (1 : ℕ) ≠ 4 by omega, show (2 : ℕ) ≠ 1 by omega,
    show (2 : ℕ) ≠ 3 by omega, show (2 : ℕ) ≠ 4 by omega,
    ↓reduceIte, h0, h1, h2, hc]
  refine ⟨trivial, by omega, ?_⟩
  exact flag_step ((exists_lt_succ_iff (fun b ↦ RootHit n b) 2 j).trans
    (or_congr Iff.rfl (rootHit_iff n (2 + j)).symm))

theorem ppStep_iter (n : ℕ) : ∀ j, PPInv n j (ppStep^[j]
    (Function.update (Function.update (Store.ofList [n]) 1 2) 2 0))
  | 0 => ⟨by simp [Store.ofList], by simp, by simp; intro b h1 h2; omega⟩
  | j + 1 => by rw [Function.iterate_succ_apply']; exact ppStep_inv (ppStep_iter n j)

theorem perfPow_iff (n : ℕ) :
    PerfPow n ↔ ∃ b, 2 ≤ b ∧ b < 2 + (n.size - 1) ∧ RootHit n b := by
  constructor
  · rintro ⟨b, m, hb, hbs, hm⟩
    exact ⟨b, hb, by omega, by rw [RootHit, iroot_eq (by omega) hm, hm]⟩
  · rintro ⟨b, hb, hbs, hh⟩
    exact ⟨b, iroot n b, hb, by omega, hh⟩

theorem perfPowProg_eval (n : ℕ) : perfPowProg.eval [n] = if PerfPow n then 1 else 0 := by
  simp only [Prog.eval, perfPowProg, run_seq, run_set, run_loop, iter_fst _ ppStep (fun _ ↦ rfl),
    Function.update_self, Expr.val]
  have e0 : Function.update (Function.update (Store.ofList [n]) 1 2) 2 0 0 = n := by
    simp [Store.ofList]
  rw [e0, (ppStep_iter n (n.size - 1)).2.2, perfPow_iff]

/-! **Fuel** -/

theorem lt_val_lt_two (a b : Expr) (σ : Store) : (Expr.lt a b).val σ < 2 := by
  simp only [Expr.val]; split <;> omega

theorem ppBody_fuel {K S n j : ℕ} (hj : j < n.size - 1) (hK : n.size + 1 ≤ K)
    (hS : n.size + 1 < S) {σ : Store} (h : PPInv n j σ) : Fuel K S ppBody σ := by
  obtain ⟨h0, h1, -⟩ := h
  have hs : 2 ^ n.size < 2 ^ S := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hn := Nat.lt_size_self n
  have hb : 2 + j < 2 ^ n.size := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have hr := (iroot_spec (n := n) (b := 2 + j) (by omega)).1
  have hrn : iroot n (2 + j) ≤ n := le_trans (Nat.le_self_pow (by omega) _) hr
  have hc := capPowProg_eval (c := iroot n (2 + j)) (b := 2 + j) (M := n + 1) (by omega)
  refine fuel_seq (fuel_call ?_ ?_) (fuel_seq (fuel_call ?_ ?_)
    (fuel_seq (fuel_set_of ?_) (fuel_set_of ?_)))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only [Expr.val] <;> omega
  · simp only [List.map_cons, List.map_nil, Expr.val, h0, h1]
    exact rootProg_fuel (by omega) (by omega) hK hS
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      simp only [Expr.val, run_call', List.map_cons, List.map_nil, Function.update_apply,
        ↓reduceIte, show (1 : ℕ) ≠ 3 by omega, show (0 : ℕ) ≠ 3 by omega, h0, h1] <;>
      [exact lt_of_le_of_lt hrn (by omega); omega; omega]
  · simp only [Expr.val, run_call', List.map_cons, List.map_nil, Function.update_apply,
      ↓reduceIte, show (1 : ℕ) ≠ 3 by omega, show (0 : ℕ) ≠ 3 by omega, h0, h1]
    exact capPowProg_fuel (by omega) (by omega) (by omega)
  · exact lt_of_lt_of_le (lt_val_lt_two _ _ _) (le_trans (by norm_num : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · simp only [Expr.val, run_set, run_call', List.map_cons, List.map_nil, Function.update_apply,
      ↓reduceIte, show (1 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 3 by omega,
      show (1 : ℕ) ≠ 4 by omega, h1]
    omega

theorem perfPowProg_fuel {K S n : ℕ} (hK : n.size + 1 ≤ K) (hS : n.size + 1 < S) :
    Fuel K S perfPowProg (Store.ofList [n]) := by
  have hs : 2 ^ n.size < 2 ^ S := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4 : 4 ≤ 2 ^ S := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num)
    (by omega))
  have e0 : Function.update (Function.update (Store.ofList [n]) 1 2) 2 0 0 = n := by
    simp [Store.ofList]
  refine fuel_seq (fuel_set_of (by simp only [Expr.val]; omega))
    (fuel_seq (fuel_set_of (by simp only [Expr.val]; omega)) (fuel_seq ?_ (fuel_set_of ?_)))
  · refine fuel_loop' ppStep (fun _ ↦ rfl) (by simp only [run_set, Expr.val]; rw [e0]; omega) ?_
    intro j hj
    simp only [run_set, Expr.val] at hj
    rw [e0] at hj
    exact ppBody_fuel hj hK hS (ppStep_iter n j)
  · simp only [run_set, run_loop, iter_fst _ ppStep (fun _ ↦ rfl), Expr.val]
    rw [e0, (ppStep_iter n (n.size - 1)).2.2]
    split <;> omega

end Uniform

end
