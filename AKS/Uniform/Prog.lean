module
/-
  # Programs with Bit Cost

  A small imperative language over `ℕ`, used to state that a network is uniform: one fixed
  `Prog` computes, from the network's parameters, a wire and a layer, that wire's partner.
  A program is a closed term that does not depend on the input, so a family computed by one
  program is uniform by construction.

  - `Expr`: registers, literals, `+ - * / %`, `<`, `=`.
  - `Prog`: assignment, sequencing, conditionals, loops whose count is evaluated once, and
    calls of fixed subprograms on a fresh store. Every loop is bounded, so `run` is total.
  - Cost counts bit operations: `+ - < =` cost the operands' bit lengths, `* / %` the product
    of their bit lengths, plus one per step. With values of `O(log n)` bits, a program running
    `polylog n` steps costs `polylog n`; unit-cost multiplication would not have this
    property, since repeated squaring builds numbers of `2^steps` bits.
-/

public import Mathlib.Data.Nat.Size
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace Uniform

/-- A register file: every register holds a natural number, `0` unless written. -/
abbrev Store := ℕ → ℕ

/-- Arithmetic expressions over registers. Comparisons return `1` for true, `0` for false.
    `size a` is the bit length of `a`, so a loop can run `log x` times: from `+ - * / % < =`
    alone, a fixed program cannot compute `⌊log₂ x⌋` cheaply. -/
inductive Expr where
  | reg (i : ℕ)
  | lit (c : ℕ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)
  | mod (a b : Expr)
  | lt (a b : Expr)
  | eq (a b : Expr)
  | size (a : Expr)

namespace Expr

/-- The value of an expression; `sub` truncates and `div`, `mod` by zero follow `Nat`. -/
def val (s : Store) : Expr → ℕ
  | reg i => s i
  | lit c => c
  | add a b => a.val s + b.val s
  | sub a b => a.val s - b.val s
  | mul a b => a.val s * b.val s
  | div a b => a.val s / b.val s
  | mod a b => a.val s % b.val s
  | lt a b => if a.val s < b.val s then 1 else 0
  | eq a b => if a.val s = b.val s then 1 else 0
  | size a => (a.val s).size

/-- Cost of a linear operation on `x` and `y`: their bit lengths, plus one. -/
def linCost (x y : ℕ) : ℕ := x.size + y.size + 1

/-- Cost of a multiplicative operation on `x` and `y`: the product of their bit lengths. -/
def mulCost (x y : ℕ) : ℕ := (x.size + 1) * (y.size + 1)

/-- The bit cost of evaluating an expression. -/
def cost (s : Store) : Expr → ℕ
  | reg _ => 1
  | lit c => c.size + 1
  | add a b => a.cost s + b.cost s + linCost (a.val s) (b.val s)
  | sub a b => a.cost s + b.cost s + linCost (a.val s) (b.val s)
  | mul a b => a.cost s + b.cost s + mulCost (a.val s) (b.val s)
  | div a b => a.cost s + b.cost s + mulCost (a.val s) (b.val s)
  | mod a b => a.cost s + b.cost s + mulCost (a.val s) (b.val s)
  | lt a b => a.cost s + b.cost s + linCost (a.val s) (b.val s)
  | eq a b => a.cost s + b.cost s + linCost (a.val s) (b.val s)
  | size a => a.cost s + (a.val s).size + 1

end Expr

/-- The store that holds `xs` in registers `0, 1, …` and `0` elsewhere. -/
def Store.ofList (xs : List ℕ) : Store := fun i ↦ xs.getD i 0

/-- Programs. `loop n body` evaluates `n` once and runs `body` that many times. `call P args dst`
    runs the fixed program `P` on a fresh store holding the values of `args` and writes its
    register `0` to `dst`; there is no recursion, so a program is a finite term. -/
inductive Prog where
  | skip
  | set (i : ℕ) (e : Expr)
  | seq (p q : Prog)
  | ite (c : Expr) (p q : Prog)
  | loop (n : Expr) (body : Prog)
  | call (P : Prog) (args : List Expr) (dst : ℕ)

namespace Prog

/-- Run `body` `k` times from `s`, accumulating cost. -/
def iter (body : Store → Store × ℕ) : ℕ → Store → Store × ℕ
  | 0, s => (s, 0)
  | k + 1, s =>
    let r := iter body k s
    let r' := body r.1
    (r'.1, r.2 + r'.2 + 1)

/-- Final store and bit cost of running a program. -/
def run : Prog → Store → Store × ℕ
  | skip, s => (s, 1)
  | set i e, s => (Function.update s i (e.val s), e.cost s + 1)
  | seq p q, s =>
    let r := p.run s
    let r' := q.run r.1
    (r'.1, r.2 + r'.2)
  | ite c p q, s =>
    let r := if c.val s ≠ 0 then p.run s else q.run s
    (r.1, r.2 + c.cost s + 1)
  | loop n body, s =>
    let r := iter body.run (n.val s) s
    (r.1, r.2 + n.cost s + 1)
  | call P args dst, s =>
    let r := P.run (Store.ofList (args.map (·.val s)))
    (Function.update s dst (r.1 0), r.2 + (args.map (·.cost s)).sum + 1)

/-- The output (register `0`) of `P` on inputs `xs`. -/
def eval (P : Prog) (xs : List ℕ) : ℕ := (P.run (Store.ofList xs)).1 0

/-- The bit cost of `P` on inputs `xs`. -/
def cost (P : Prog) (xs : List ℕ) : ℕ := (P.run (Store.ofList xs)).2

@[simp] theorem run_seq (p q : Prog) (s : Store) :
    (seq p q).run s = ((q.run (p.run s).1).1, (p.run s).2 + (q.run (p.run s).1).2) := rfl

@[simp] theorem run_set (i : ℕ) (e : Expr) (s : Store) :
    (set i e).run s = (Function.update s i (e.val s), e.cost s + 1) := rfl

theorem run_ite (c : Expr) (p q : Prog) (s : Store) :
    (ite c p q).run s =
      ((if c.val s ≠ 0 then p.run s else q.run s).1,
        (if c.val s ≠ 0 then p.run s else q.run s).2 + c.cost s + 1) := rfl

theorem run_loop (n : Expr) (body : Prog) (s : Store) :
    (loop n body).run s =
      ((iter body.run (n.val s) s).1, (iter body.run (n.val s) s).2 + n.cost s + 1) := rfl

theorem run_call (P : Prog) (args : List Expr) (dst : ℕ) (s : Store) :
    (call P args dst).run s =
      (Function.update s dst ((P.run (Store.ofList (args.map (·.val s)))).1 0),
        (P.run (Store.ofList (args.map (·.val s)))).2 + (args.map (·.cost s)).sum + 1) := rfl

/-- `run_call` in terms of `eval` and `cost`. -/
theorem run_call' (P : Prog) (args : List Expr) (dst : ℕ) (s : Store) :
    (call P args dst).run s =
      (Function.update s dst (P.eval (args.map (·.val s))),
        P.cost (args.map (·.val s)) + (args.map (·.cost s)).sum + 1) := rfl

/-- A loop whose body costs at most `c` per pass costs at most `k (c + 1)`. -/
theorem iter_cost_le (body : Store → Store × ℕ) (c : ℕ) (hc : ∀ s, (body s).2 ≤ c) :
    ∀ k s, (iter body k s).2 ≤ k * (c + 1)
  | 0, _ => by simp [iter]
  | k + 1, s => by
    have := iter_cost_le body c hc k s
    have := hc (iter body k s).1
    simp only [iter]
    rw [Nat.add_mul, Nat.one_mul]
    omega

end Prog

/-- Registers as call arguments. -/
def regs (l : List ℕ) : List Expr := l.map Expr.reg

@[simp] theorem regs_val (l : List ℕ) (s : Store) : (regs l).map (·.val s) = l.map s := by
  simp [regs, Expr.val]

@[simp] theorem regs_cost (l : List ℕ) (s : Store) : ((regs l).map (·.cost s)).sum = l.length := by
  unfold regs
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih, show Expr.cost s (Expr.reg x) = 1 from rfl, Nat.add_comm]

/-! **Polylog cost** -/

/-- The largest entry of a list of naturals, `0` for the empty list. -/
def maxIn (xs : List ℕ) : ℕ := xs.foldr max 0

/-- `P` costs at most `c (b + 1)^d` on every input in `dom`, where `b` is the bit length of
    its largest input: polylog in the inputs' magnitude, with explicit constants. -/
def CostLe (P : Prog) (dom : List ℕ → Prop) (c d : ℕ) : Prop :=
  ∀ xs, dom xs → P.cost xs ≤ c * ((maxIn xs).size + 1) ^ d

end Uniform

end
