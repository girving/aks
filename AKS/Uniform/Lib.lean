module
/-
  # Tools for Program Proofs

  `Expr.cost_le`: an expression whose leaves and operands are below `2^S` costs at most
  `nodes · (S + 1)^2`. `Prog.iter_fst` and `Prog.iter_cost_le_of`: loops as iterates.
  `pow2Prog`: `2^e` by repeated doubling, at cost `O((e + 1)^2)`.
-/

public import AKS.Uniform.Prog
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Uniform

namespace Expr

/-- The number of nodes of an expression. -/
def nodes : Expr → ℕ
  | reg _ => 1
  | lit _ => 1
  | add a b => a.nodes + b.nodes + 1
  | sub a b => a.nodes + b.nodes + 1
  | mul a b => a.nodes + b.nodes + 1
  | div a b => a.nodes + b.nodes + 1
  | mod a b => a.nodes + b.nodes + 1
  | lt a b => a.nodes + b.nodes + 1
  | eq a b => a.nodes + b.nodes + 1
  | size a => a.nodes + 1

/-- Every literal and every operand value of `e` is below `2^S`. -/
def Small (s : Store) (S : ℕ) : Expr → Prop
  | reg _ => True
  | lit c => c < 2 ^ S
  | add a b => a.val s < 2 ^ S ∧ b.val s < 2 ^ S ∧ a.Small s S ∧ b.Small s S
  | sub a b => a.val s < 2 ^ S ∧ b.val s < 2 ^ S ∧ a.Small s S ∧ b.Small s S
  | mul a b => a.val s < 2 ^ S ∧ b.val s < 2 ^ S ∧ a.Small s S ∧ b.Small s S
  | div a b => a.val s < 2 ^ S ∧ b.val s < 2 ^ S ∧ a.Small s S ∧ b.Small s S
  | mod a b => a.val s < 2 ^ S ∧ b.val s < 2 ^ S ∧ a.Small s S ∧ b.Small s S
  | lt a b => a.val s < 2 ^ S ∧ b.val s < 2 ^ S ∧ a.Small s S ∧ b.Small s S
  | eq a b => a.val s < 2 ^ S ∧ b.val s < 2 ^ S ∧ a.Small s S ∧ b.Small s S
  | size a => a.val s < 2 ^ S ∧ a.Small s S

theorem linCost_le {x y S : ℕ} (hx : x < 2 ^ S) (hy : y < 2 ^ S) : linCost x y ≤ (S + 1) ^ 2 := by
  have := Nat.size_le.mpr hx; have := Nat.size_le.mpr hy
  unfold linCost; nlinarith

theorem mulCost_le {x y S : ℕ} (hx : x < 2 ^ S) (hy : y < 2 ^ S) : mulCost x y ≤ (S + 1) ^ 2 := by
  have := Nat.size_le.mpr hx; have := Nat.size_le.mpr hy
  unfold mulCost; rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)

theorem cost_le (s : Store) (S : ℕ) : ∀ e : Expr, e.Small s S → e.cost s ≤ e.nodes * (S + 1) ^ 2
  | reg _, _ => by
    have : 0 < (S + 1) ^ 2 := by positivity
    simp only [cost, nodes]; omega
  | lit c, h => by
    have := Nat.size_le.mpr (show c < 2 ^ S from h)
    simp only [cost, nodes]; nlinarith
  | add a b, ⟨ha, hb, sa, sb⟩ => by
    have := cost_le s S a sa; have := cost_le s S b sb; have := linCost_le ha hb
    simp only [cost, nodes]; nlinarith
  | sub a b, ⟨ha, hb, sa, sb⟩ => by
    have := cost_le s S a sa; have := cost_le s S b sb; have := linCost_le ha hb
    simp only [cost, nodes]; nlinarith
  | mul a b, ⟨ha, hb, sa, sb⟩ => by
    have := cost_le s S a sa; have := cost_le s S b sb; have := mulCost_le ha hb
    simp only [cost, nodes]; nlinarith
  | div a b, ⟨ha, hb, sa, sb⟩ => by
    have := cost_le s S a sa; have := cost_le s S b sb; have := mulCost_le ha hb
    simp only [cost, nodes]; nlinarith
  | mod a b, ⟨ha, hb, sa, sb⟩ => by
    have := cost_le s S a sa; have := cost_le s S b sb; have := mulCost_le ha hb
    simp only [cost, nodes]; nlinarith
  | lt a b, ⟨ha, hb, sa, sb⟩ => by
    have := cost_le s S a sa; have := cost_le s S b sb; have := linCost_le ha hb
    simp only [cost, nodes]; nlinarith
  | eq a b, ⟨ha, hb, sa, sb⟩ => by
    have := cost_le s S a sa; have := cost_le s S b sb; have := linCost_le ha hb
    simp only [cost, nodes]; nlinarith
  | size a, ⟨ha, sa⟩ => by
    have := cost_le s S a sa; have := Nat.size_le.mpr ha
    simp only [cost, nodes]; nlinarith

end Expr

namespace Prog

theorem iter_fst (body : Store → Store × ℕ) (f : Store → Store) (hf : ∀ s, (body s).1 = f s) :
    ∀ k s, (iter body k s).1 = f^[k] s
  | 0, _ => rfl
  | k + 1, s => by
    simp only [iter, hf, iter_fst body f hf k s, Function.iterate_succ_apply']

/-- A loop costs at most `k (c + 1)` when every pass it makes costs at most `c`. -/
theorem iter_cost_le_of (body : Store → Store × ℕ) (f : Store → Store)
    (hf : ∀ s, (body s).1 = f s) (c : ℕ) :
    ∀ k s, (∀ j < k, (body (f^[j] s)).2 ≤ c) → (iter body k s).2 ≤ k * (c + 1)
  | 0, _, _ => by simp [iter]
  | k + 1, s, h => by
    have h1 := iter_cost_le_of body f hf c k s fun j hj ↦ h j (by omega)
    have h2 := h k (by omega)
    rw [← iter_fst body f hf k s] at h2
    simp only [iter]
    rw [Nat.add_mul, Nat.one_mul]
    omega

end Prog

/-! **Powers of two** -/

/-- `2^e` for input `e`, by doubling `e` times. -/
def pow2Prog : Prog :=
  .seq (.set 1 (.lit 1))
    (.seq (.loop (.reg 0) (.set 1 (.add (.reg 1) (.reg 1)))) (.set 0 (.reg 1)))

/-- One doubling pass. -/
def pow2Step (s : Store) : Store := Function.update s 1 (s 1 + s 1)

theorem pow2Step_iter (s : Store) : ∀ j, (pow2Step^[j] s) 1 = s 1 * 2 ^ j
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', pow2Step, Function.update_self, pow2Step_iter s j]
    ring

theorem pow2Step_iter_ne (s : Store) {i : ℕ} (hi : i ≠ 1) : ∀ j, (pow2Step^[j] s) i = s i
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', pow2Step, Function.update_of_ne hi, pow2Step_iter_ne s hi j]

theorem pow2_body (s : Store) :
    ((Prog.set 1 (.add (.reg 1) (.reg 1))).run s).1 = pow2Step s := rfl

theorem pow2Prog_eval (e : ℕ) : pow2Prog.eval [e] = 2 ^ e := by
  simp only [Prog.eval, pow2Prog, Prog.run_seq, Prog.run_set, Prog.run_loop,
    Prog.iter_fst _ pow2Step pow2_body]
  simp [pow2Step_iter, Expr.val, Store.ofList]

theorem pow2Prog_cost (e : ℕ) : pow2Prog.cost [e] ≤ 8 * (e + 3) ^ 3 := by
  have hloop := Prog.iter_cost_le_of _ pow2Step pow2_body (3 * (e + 3) ^ 2 + 1) e
      (Function.update (Store.ofList [e]) 1 1) fun j hj ↦ by
    have hv : (pow2Step^[j] (Function.update (Store.ofList [e]) 1 1)) 1 = 2 ^ j := by
      rw [pow2Step_iter]; simp
    have hlt : 2 ^ j < 2 ^ (e + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := Expr.cost_le (pow2Step^[j] (Function.update (Store.ofList [e]) 1 1)) (e + 2)
      (.add (.reg 1) (.reg 1)) ⟨by simp [Expr.val, hv, hlt], by simp [Expr.val, hv, hlt], trivial,
        trivial⟩
    rw [show e + 2 + 1 = e + 3 by omega] at this
    simp only [Prog.run_set, Expr.nodes] at this ⊢
    omega
  simp only [Prog.cost, pow2Prog, Prog.run_seq, Prog.run_set, Prog.run_loop, Expr.cost]
  have h1 : Expr.val (Store.ofList [e]) (Expr.lit 1) = 1 := rfl
  have h0 : Expr.val (Function.update (Store.ofList [e]) 1 1) (Expr.reg 0) = e := by
    simp [Expr.val, Store.ofList]
  rw [h1, h0, Nat.size_one]
  nlinarith

end Uniform

end
