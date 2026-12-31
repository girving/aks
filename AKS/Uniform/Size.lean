module
/-
  # Values Are Bounded by Cost

  Every value a program computes has bit length at most the largest input bit length plus the
  cost spent so far (`Prog.size_run_le`). Cost proofs for composite programs can then bound the
  sizes of intermediate values, such as a sub-network's depth, by costs already bounded, without
  tracking sizes separately.
-/

public import AKS.Uniform.Prog
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Uniform

theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  rw [pow_succ]
  omega

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  nlinarith [Nat.zero_le a, Nat.zero_le b]

theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h

theorem size_le_one_of_le_one {a : ℕ} (h : a ≤ 1) : a.size ≤ 1 := by
  rw [Nat.size_le]; omega

theorem le_sum_of_mem {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ l.sum
  | _ :: _, List.Mem.head _ => by simp
  | y :: _, List.Mem.tail _ h => by have := le_sum_of_mem h; simp only [List.sum_cons]; omega

namespace Expr

/-- An expression's value has bit length at most the store's plus the expression's cost. -/
theorem size_val_le (s : Store) (M : ℕ) (hs : ∀ i, (s i).size ≤ M) :
    ∀ e : Expr, (e.val s).size ≤ M + e.cost s
  | reg i => by simp only [val, cost]; have := hs i; omega
  | lit c => by simp only [val, cost]; omega
  | add a b => by
    simp only [val, cost, linCost]
    have := size_add_le (a.val s) (b.val s)
    omega
  | sub a b => by
    simp only [val, cost, linCost]
    have := size_le_of_le (Nat.sub_le (a.val s) (b.val s))
    have := size_val_le s M hs a
    omega
  | mul a b => by
    simp only [val, cost, mulCost]
    have := size_mul_le (a.val s) (b.val s)
    nlinarith
  | div a b => by
    simp only [val, cost, mulCost]
    have := size_le_of_le (Nat.div_le_self (a.val s) (b.val s))
    have := size_val_le s M hs a
    nlinarith
  | mod a b => by
    simp only [val, cost, mulCost]
    have := size_le_of_le (Nat.mod_le (a.val s) (b.val s))
    have := size_val_le s M hs a
    nlinarith
  | lt a b => by
    simp only [val, cost, linCost]
    have := size_le_one_of_le_one (show (if a.val s < b.val s then 1 else 0) ≤ 1 by split <;> omega)
    omega
  | eq a b => by
    simp only [val, cost, linCost]
    have := size_le_one_of_le_one (show (if a.val s = b.val s then 1 else 0) ≤ 1 by split <;> omega)
    omega
  | size a => by
    simp only [val, cost]
    have : ((a.val s).size).size ≤ (a.val s).size := Nat.size_le.2 Nat.lt_two_pow_self
    omega

end Expr

namespace Prog

/-- The property of a run that its values stay within the start's size plus its cost. -/
def SizeOk (f : Store → Store × ℕ) : Prop :=
  ∀ s M, (∀ i, (s i).size ≤ M) → ∀ i, ((f s).1 i).size ≤ M + (f s).2

theorem iter_sizeOk {body : Store → Store × ℕ} (h : SizeOk body) : ∀ k, SizeOk (iter body k)
  | 0 => fun s M hs i ↦ by simp only [iter]; have := hs i; omega
  | k + 1 => fun s M hs i ↦ by
    simp only [iter]
    have h1 := iter_sizeOk h k s M hs
    have h2 := h (iter body k s).1 (M + (iter body k s).2) h1 i
    omega

/-- Every value a program computes has bit length at most the start's plus the cost. -/
theorem sizeOk : ∀ P : Prog, SizeOk P.run
  | skip => fun s M hs i ↦ by simp only [run]; have := hs i; omega
  | set j e => fun s M hs i ↦ by
    simp only [run]
    by_cases h : i = j
    · subst h; rw [Function.update_self]; have := Expr.size_val_le s M hs e; omega
    · rw [Function.update_of_ne h]; have := hs i; omega
  | seq p q => fun s M hs i ↦ by
    simp only [run]
    have h1 := sizeOk p s M hs
    have h2 := sizeOk q (p.run s).1 (M + (p.run s).2) h1 i
    omega
  | ite c p q => fun s M hs i ↦ by
    simp only [run]
    split
    · have := sizeOk p s M hs i; omega
    · have := sizeOk q s M hs i; omega
  | loop n body => fun s M hs i ↦ by
    simp only [run]
    have := iter_sizeOk (sizeOk body) (n.val s) s M hs i
    omega
  | call P args dst => fun s M hs i ↦ by
    simp only [run]
    set A := (args.map (·.cost s)).sum
    have hf : ∀ j, (Store.ofList (args.map (·.val s)) j).size ≤ M + A := fun j ↦ by
      simp only [Store.ofList, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases h : args[j]? with
      | none => simp
      | some e =>
        have he := Expr.size_val_le s M hs e
        have hle : e.cost s ≤ A := le_sum_of_mem (List.mem_map.mpr ⟨e, List.mem_of_getElem? h, rfl⟩)
        simp only [Option.map_some, Option.getD_some]
        omega
    by_cases h : i = dst
    · subst h; rw [Function.update_self]
      have := sizeOk P _ (M + A) hf 0
      omega
    · rw [Function.update_of_ne h]; have := hs i; omega

/-- The output of `P` on `xs` has bit length at most the largest input's plus the cost. -/
theorem size_eval_le (P : Prog) (xs : List ℕ) (M : ℕ) (hM : ∀ x ∈ xs, x.size ≤ M) :
    (P.eval xs).size ≤ M + P.cost xs := by
  apply sizeOk P (Store.ofList xs) M _ 0
  intro j
  simp only [Store.ofList, List.getD_eq_getElem?_getD]
  cases h : xs[j]? with
  | none => simp
  | some a => simpa using hM a (List.mem_of_getElem? h)

end Prog

end Uniform

end
