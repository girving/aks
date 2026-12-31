module
/-
  # Expression Costs from Register Bounds

  `Expr.cost_le_uniform`: if every register and every literal is below `2^S₀`, an expression
  costs at most `nodes · (S₀ · nodes + 1)^2`. Each operation at most squares a value or adds
  one bit, so every intermediate value is below `2^(S₀ · nodes)` (`Expr.val_lt_pow`), and
  `Expr.cost_le` applies. Cost proofs then need only bounds on registers, not on subterms.
-/

public import AKS.Uniform.Lib

@[expose] public section

namespace Uniform

namespace Expr

/-- The largest literal in an expression. -/
def maxLit : Expr → ℕ
  | reg _ => 0
  | lit c => c
  | add a b => max a.maxLit b.maxLit
  | sub a b => max a.maxLit b.maxLit
  | mul a b => max a.maxLit b.maxLit
  | div a b => max a.maxLit b.maxLit
  | mod a b => max a.maxLit b.maxLit
  | lt a b => max a.maxLit b.maxLit
  | eq a b => max a.maxLit b.maxLit
  | size a => a.maxLit

theorem nodes_pos : ∀ e : Expr, 1 ≤ e.nodes
  | reg _ | lit _ => le_rfl
  | add _ _ | sub _ _ | mul _ _ | div _ _ | mod _ _ | lt _ _ | eq _ _ | size _ => by
    simp only [nodes]; omega

theorem size_le_self (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

theorem pow_mono_mul {S₀ m n : ℕ} (h : m ≤ n) : 2 ^ (S₀ * m) ≤ 2 ^ (S₀ * n) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h)

variable {s : Store} {S₀ : ℕ}

/-- Two operands below `2^(S₀ m)` and `2^(S₀ n)` add to below `2^(S₀ (m + n + 1))`. -/
theorem add_lt_pow (hS : 1 ≤ S₀) {x y m n : ℕ} (hx : x < 2 ^ (S₀ * m)) (hy : y < 2 ^ (S₀ * n)) :
    x + y < 2 ^ (S₀ * (m + n + 1)) := by
  have h1 : 2 ^ (S₀ * m) ≤ 2 ^ (S₀ * (m + n)) := pow_mono_mul (by omega)
  have h2 : 2 ^ (S₀ * n) ≤ 2 ^ (S₀ * (m + n)) := pow_mono_mul (by omega)
  have h3 : 2 ^ (S₀ * (m + n)) * 2 ≤ 2 ^ (S₀ * (m + n + 1)) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_succ]; omega)
  omega

theorem mul_lt_pow {x y m n : ℕ} (hx : x < 2 ^ (S₀ * m)) (hy : y < 2 ^ (S₀ * n)) :
    x * y < 2 ^ (S₀ * (m + n + 1)) :=
  calc x * y < 2 ^ (S₀ * m) * 2 ^ (S₀ * n) := Nat.mul_lt_mul'' hx hy
    _ = 2 ^ (S₀ * (m + n)) := by rw [← pow_add, Nat.mul_add]
    _ ≤ _ := pow_mono_mul (by omega)

theorem lt_pow_left {x y m n : ℕ} (hxy : y ≤ x) (hx : x < 2 ^ (S₀ * m)) :
    y < 2 ^ (S₀ * (m + n + 1)) :=
  lt_of_le_of_lt hxy (lt_of_lt_of_le hx (pow_mono_mul (by omega)))

theorem one_lt_pow (hS : 1 ≤ S₀) {y n : ℕ} (hy : y ≤ 1) (hn : 1 ≤ n) : y < 2 ^ (S₀ * n) := by
  have : 2 ^ 1 ≤ 2 ^ (S₀ * n) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega)))
  omega

/-- Every value is below `2^(S₀ · nodes)`. -/
theorem val_lt_pow (hS : 1 ≤ S₀) (hs : ∀ i, s i < 2 ^ S₀) :
    ∀ e : Expr, e.maxLit < 2 ^ S₀ → e.val s < 2 ^ (S₀ * e.nodes)
  | reg i, _ => by simpa [val, nodes] using hs i
  | lit c, h => by simpa [val, nodes, maxLit] using h
  | add a b, h => by
    simp only [maxLit, max_lt_iff] at h
    exact add_lt_pow hS (val_lt_pow hS hs a h.1) (val_lt_pow hS hs b h.2)
  | sub a b, h => by
    simp only [maxLit, max_lt_iff] at h
    exact lt_pow_left (Nat.sub_le _ _) (val_lt_pow hS hs a h.1)
  | mul a b, h => by
    simp only [maxLit, max_lt_iff] at h
    exact mul_lt_pow (val_lt_pow hS hs a h.1) (val_lt_pow hS hs b h.2)
  | div a b, h => by
    simp only [maxLit, max_lt_iff] at h
    exact lt_pow_left (Nat.div_le_self _ _) (val_lt_pow hS hs a h.1)
  | mod a b, h => by
    simp only [maxLit, max_lt_iff] at h
    exact lt_pow_left (Nat.mod_le _ _) (val_lt_pow hS hs a h.1)
  | lt a b, _ => one_lt_pow hS (by simp only [val]; split <;> omega) (nodes_pos _)
  | eq a b, _ => one_lt_pow hS (by simp only [val]; split <;> omega) (nodes_pos _)
  | size a, h => by
    simp only [maxLit] at h
    have := val_lt_pow hS hs a h
    simp only [val, nodes]
    exact lt_of_le_of_lt (size_le_self _) (lt_of_lt_of_le this (pow_mono_mul (by omega)))

theorem small_of_lt (hS : 1 ≤ S₀) (hs : ∀ i, s i < 2 ^ S₀) {N : ℕ} :
    ∀ e : Expr, e.nodes ≤ N → e.maxLit < 2 ^ S₀ → e.Small s (S₀ * N)
  | reg _, _, _ => trivial
  | lit c, hn, h => by
    simp only [maxLit] at h
    exact lt_of_lt_of_le h (by
      calc 2 ^ S₀ = 2 ^ (S₀ * 1) := by rw [Nat.mul_one]
        _ ≤ _ := pow_mono_mul (by simp only [nodes] at hn; omega))
  | add a b, hn, h | sub a b, hn, h | mul a b, hn, h | div a b, hn, h | mod a b, hn, h
  | lt a b, hn, h | eq a b, hn, h => by
    simp only [maxLit, max_lt_iff, nodes] at h hn
    exact ⟨lt_of_lt_of_le (val_lt_pow hS hs a h.1) (pow_mono_mul (by omega)),
      lt_of_lt_of_le (val_lt_pow hS hs b h.2) (pow_mono_mul (by omega)),
      small_of_lt hS hs a (by omega) h.1, small_of_lt hS hs b (by omega) h.2⟩
  | size a, hn, h => by
    simp only [maxLit, nodes] at h hn
    exact ⟨lt_of_lt_of_le (val_lt_pow hS hs a h) (pow_mono_mul (by omega)),
      small_of_lt hS hs a (by omega) h⟩

/-- If every register and literal is below `2^S₀`, the cost is at most
    `nodes · (S₀ · nodes + 1)^2`. -/
theorem cost_le_uniform (hS : 1 ≤ S₀) (hs : ∀ i, s i < 2 ^ S₀) (e : Expr)
    (hl : e.maxLit < 2 ^ S₀) : e.cost s ≤ e.nodes * (S₀ * e.nodes + 1) ^ 2 :=
  cost_le s _ e (small_of_lt hS hs e le_rfl hl)

/-- A crude bound for any expression of at most `100` nodes with literals at most `2`. -/
theorem cost_le_small (hS : 2 ≤ S₀) (hs : ∀ i, s i < 2 ^ S₀) (e : Expr) (hn : e.nodes ≤ 100)
    (hl : e.maxLit ≤ 2) : e.cost s ≤ 10 ^ 6 * (S₀ + 1) ^ 2 := by
  have h4 : 4 ≤ 2 ^ S₀ := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) hS
  have h := cost_le_uniform (by omega) hs e (by omega)
  have h2 : e.nodes * (S₀ * e.nodes + 1) ^ 2 ≤ 100 * (S₀ * 100 + 1) ^ 2 :=
    Nat.mul_le_mul hn (Nat.pow_le_pow_left (by nlinarith) 2)
  have h3 : 100 * (S₀ * 100 + 1) ^ 2 ≤ 10 ^ 6 * (S₀ + 1) ^ 2 := by nlinarith
  omega

end Expr

/-! **Bounded stores** -/

/-- The crude cost of one small expression. -/
def smallCost (S₀ : ℕ) : ℕ := 10 ^ 6 * (S₀ + 1) ^ 2

theorem ofList_lt {xs : List ℕ} {S : ℕ} (h : ∀ x ∈ xs, x < 2 ^ S) : ∀ i, Store.ofList xs i < 2 ^ S := by
  intro i
  unfold Store.ofList
  rw [List.getD_eq_getElem?_getD]
  cases hx : xs[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hx)

theorem update_lt {σ : Store} {S x : ℕ} (hσ : ∀ j, σ j < 2 ^ S) (hx : x < 2 ^ S) (i : ℕ) :
    ∀ j, Function.update σ i x j < 2 ^ S := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hx
  · simpa [h] using hσ j

theorem Prog.set_cost (σ : Store) (i : ℕ) (e : Expr) : ((Prog.set i e).run σ).2 = e.cost σ + 1 := rfl

theorem Prog.call_cost (P : Prog) (args : List Expr) (dst : ℕ) (σ : Store) :
    ((Prog.call P args dst).run σ).2 = P.cost (args.map (·.val σ)) + (args.map (·.cost σ)).sum + 1 :=
  rfl

theorem args_cost_le {S₀ : ℕ} {σ : Store} (hS : 2 ≤ S₀) (hs : ∀ i, σ i < 2 ^ S₀) :
    ∀ args : List Expr, (∀ e ∈ args, e.nodes ≤ 100 ∧ e.maxLit ≤ 2) →
      (args.map (·.cost σ)).sum ≤ args.length * smallCost S₀
  | [], _ => by simp
  | e :: args, h => by
    have h1 := Expr.cost_le_small hS hs e (h e List.mem_cons_self).1 (h e List.mem_cons_self).2
    have h2 := args_cost_le hS hs args fun e he ↦ h e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.sum_cons, List.length_cons, smallCost] at h1 h2 ⊢
    nlinarith

theorem vals_lt {S₀ : ℕ} {σ : Store} : ∀ args : List Expr, (∀ e ∈ args, e.val σ < 2 ^ S₀) →
    ∀ x ∈ args.map (·.val σ), x < 2 ^ S₀ := by
  intro args h x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact h e he

end Uniform

end
