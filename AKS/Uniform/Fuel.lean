module
/-
  # Cost from Value Bounds

  `Prog.cost_le_of_fuel`: if every value a program writes or passes to a call is below `2^S`,
  every literal is below `2^S`, and every loop runs at most `K` times (`Prog.Fuel K S`), the
  program costs at most `wt K P · (S · N + 1)^2`, `N` its largest expression. `wt K P` is a
  static weight, at most `wtC P · (K + 1)^depth P` (`Prog.wt_le`). Cost proofs then reduce to
  value bounds, which value proofs usually give for free.
-/

public import AKS.Uniform.ExprBound

@[expose] public section

namespace Uniform

namespace Prog

/-- The static weight of a program when every loop runs at most `K` times. -/
def wt (K : ℕ) : Prog → ℕ
  | skip => 1
  | set _ e => e.nodes + 1
  | seq p q => wt K p + wt K q
  | ite c p q => c.nodes + 1 + (wt K p + wt K q)
  | loop n body => n.nodes + 1 + K * (wt K body + 1)
  | call P args _ => wt K P + (args.map Expr.nodes).sum + 1

/-- The constant in `wt_le`. -/
def wtC : Prog → ℕ
  | skip => 1
  | set _ e => e.nodes + 1
  | seq p q => wtC p + wtC q
  | ite c p q => c.nodes + 1 + (wtC p + wtC q)
  | loop n body => n.nodes + 1 + (wtC body + 1)
  | call P args _ => wtC P + (args.map Expr.nodes).sum + 1

/-- The loop nesting depth, through calls. -/
def depth : Prog → ℕ
  | skip | set _ _ => 0
  | seq p q | ite _ p q => max (depth p) (depth q)
  | loop _ body => depth body + 1
  | call P _ _ => depth P

/-- The largest expression, through calls. -/
def maxNodes : Prog → ℕ
  | skip => 0
  | set _ e => e.nodes
  | seq p q => max (maxNodes p) (maxNodes q)
  | ite c p q => max c.nodes (max (maxNodes p) (maxNodes q))
  | loop n body => max n.nodes (maxNodes body)
  | call P args _ => max (maxNodes P) (List.foldr max 0 (args.map Expr.nodes))

/-- The largest literal, through calls. -/
def maxLit : Prog → ℕ
  | skip => 0
  | set _ e => e.maxLit
  | seq p q => max (maxLit p) (maxLit q)
  | ite c p q => max c.maxLit (max (maxLit p) (maxLit q))
  | loop n body => max n.maxLit (maxLit body)
  | call P args _ => max (maxLit P) (List.foldr max 0 (args.map Expr.maxLit))

/-- The run stays within `K` passes per loop and values below `2^S`: every value written and
    every call argument is below `2^S`. -/
def Fuel (K S : ℕ) : Prog → Store → Prop
  | skip, _ => True
  | set _ e, σ => e.val σ < 2 ^ S
  | seq p q, σ => Fuel K S p σ ∧ Fuel K S q (p.run σ).1
  | ite c p q, σ => if c.val σ ≠ 0 then Fuel K S p σ else Fuel K S q σ
  | loop n body, σ =>
    n.val σ ≤ K ∧ ∀ j < n.val σ, Fuel K S body ((fun s ↦ (body.run s).1)^[j] σ)
  | call P args _, σ =>
    (∀ e ∈ args, e.val σ < 2 ^ S) ∧ Fuel K S P (Store.ofList (args.map (·.val σ)))

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem foldr_max_lt {l : List ℕ} {b : ℕ} (h : l.foldr max 0 < b) :
    ∀ x ∈ l, x < b := fun _ hx ↦ lt_of_le_of_lt (le_foldr_max hx) h

/-- One expression of at most `N` nodes with literals below `2^S` on a bounded store. -/
theorem expr_cost {S N : ℕ} (hS : 1 ≤ S) {σ : Store} (hσ : ∀ i, σ i < 2 ^ S) (e : Expr)
    (hn : e.nodes ≤ N) (hl : e.maxLit < 2 ^ S) :
    e.cost σ ≤ e.nodes * (S * N + 1) ^ 2 := by
  have h := Expr.cost_le_uniform hS hσ e hl
  exact le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) 2))

theorem args_cost {S N : ℕ} (hS : 1 ≤ S) {σ : Store} (hσ : ∀ i, σ i < 2 ^ S) :
    ∀ args : List Expr, (∀ e ∈ args, e.nodes ≤ N ∧ e.maxLit < 2 ^ S) →
      (args.map (·.cost σ)).sum ≤ (args.map Expr.nodes).sum * (S * N + 1) ^ 2
  | [], _ => by simp
  | e :: args, h => by
    have h1 := expr_cost hS hσ e (h e List.mem_cons_self).1 (h e List.mem_cons_self).2
    have h2 := args_cost hS hσ args fun e he ↦ h e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mul]; omega

/-- The cost bound: a run with fuel costs at most `wt K P · (S N + 1)^2` and keeps the store
    below `2^S`. -/
theorem cost_le_of_fuel {K S N : ℕ} (hS : 1 ≤ S) :
    ∀ (P : Prog) (σ : Store), (∀ i, σ i < 2 ^ S) → P.maxNodes ≤ N → P.maxLit < 2 ^ S →
      Fuel K S P σ → (P.run σ).2 ≤ wt K P * (S * N + 1) ^ 2 ∧ ∀ i, (P.run σ).1 i < 2 ^ S
  | skip, σ, hσ, _, _, _ => by
    refine ⟨?_, hσ⟩
    simp only [run, wt, Nat.one_mul]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | set i e, σ, hσ, hn, hl, hf => by
    simp only [maxNodes, maxLit, Fuel] at hn hl hf
    have := expr_cost hS hσ e hn hl
    have h1 : 1 ≤ (S * N + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine ⟨?_, update_lt hσ hf i⟩
    simp only [run, wt, Nat.add_mul, Nat.one_mul]; omega
  | seq p q, σ, hσ, hn, hl, hf => by
    simp only [maxNodes, maxLit, Fuel, max_le_iff, max_lt_iff] at hn hl hf
    have hp := cost_le_of_fuel hS p σ hσ hn.1 hl.1 hf.1
    have hq := cost_le_of_fuel hS q _ hp.2 hn.2 hl.2 hf.2
    refine ⟨?_, hq.2⟩
    simp only [run, wt, Nat.add_mul]; omega
  | ite c p q, σ, hσ, hn, hl, hf => by
    simp only [maxNodes, maxLit, Fuel, max_le_iff, max_lt_iff] at hn hl hf
    have hc := expr_cost hS hσ c hn.1 hl.1
    have h1 : 1 ≤ (S * N + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [run_ite]
    by_cases h : c.val σ ≠ 0
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte] at hf ⊢
      have hp := cost_le_of_fuel hS p σ hσ hn.2.1 hl.2.1 hf
      refine ⟨?_, hp.2⟩
      simp only [wt, Nat.add_mul, Nat.one_mul]; nlinarith
    · simp only [h, ↓reduceIte] at hf ⊢
      have hq := cost_le_of_fuel hS q σ hσ hn.2.2 hl.2.2 hf
      refine ⟨?_, hq.2⟩
      simp only [wt, Nat.add_mul, Nat.one_mul]; nlinarith
  | loop n body, σ, hσ, hn, hl, hf => by
    simp only [maxNodes, maxLit, Fuel, max_le_iff, max_lt_iff] at hn hl hf
    obtain ⟨hK, hj⟩ := hf
    have hc := expr_cost hS hσ n hn.1 hl.1
    have h1 : 1 ≤ (S * N + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    set f := fun s ↦ (body.run s).1
    have hb : ∀ j, j ≤ n.val σ → ∀ i, (f^[j] σ) i < 2 ^ S := by
      intro j
      induction j with
      | zero => intro _; exact hσ
      | succ j ih =>
        intro hj'
        rw [Function.iterate_succ_apply']
        exact (cost_le_of_fuel hS body _ (ih (by omega)) hn.2 hl.2 (hj j (by omega))).2
    have hloop := iter_cost_le_of body.run f (fun _ ↦ rfl) (wt K body * (S * N + 1) ^ 2)
      (n.val σ) σ fun j hj' ↦
        (cost_le_of_fuel hS body _ (hb j hj'.le) hn.2 hl.2 (hj j hj')).1
    refine ⟨?_, ?_⟩
    · rw [run_loop]
      simp only [wt]
      have e1 : n.val σ * (wt K body * (S * N + 1) ^ 2 + 1) ≤
          K * (wt K body + 1) * (S * N + 1) ^ 2 := by
        calc n.val σ * (wt K body * (S * N + 1) ^ 2 + 1)
            ≤ K * (wt K body * (S * N + 1) ^ 2 + 1) := Nat.mul_le_mul_right _ hK
          _ ≤ K * ((wt K body + 1) * (S * N + 1) ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
          _ = _ := by ring
      nlinarith
    · rw [run_loop, iter_fst body.run f (fun _ ↦ rfl)]
      exact hb _ le_rfl
  | call P args dst, σ, hσ, hn, hl, hf => by
    simp only [maxNodes, maxLit, Fuel, max_le_iff, max_lt_iff] at hn hl hf
    obtain ⟨ha, hP⟩ := hf
    have hargs : ∀ e ∈ args, e.nodes ≤ N ∧ e.maxLit < 2 ^ S := fun e he ↦
      ⟨le_trans (le_foldr_max (List.mem_map.mpr ⟨e, he, rfl⟩)) hn.2,
        foldr_max_lt hl.2 _ (List.mem_map.mpr ⟨e, he, rfl⟩)⟩
    have h0 : ∀ i, Store.ofList (args.map (·.val σ)) i < 2 ^ S := ofList_lt (vals_lt args ha)
    have hc := cost_le_of_fuel hS P _ h0 hn.1 hl.1 hP
    have hA := args_cost hS hσ args hargs
    have h1 : 1 ≤ (S * N + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine ⟨?_, ?_⟩
    · rw [run_call]
      simp only [wt, Nat.add_mul, Nat.one_mul]
      omega
    · rw [run_call]; exact update_lt hσ (hc.2 0) dst

/-- The static weight is polynomial in the loop bound. -/
theorem wt_le (K : ℕ) : ∀ P : Prog, wt K P ≤ wtC P * (K + 1) ^ depth P
  | skip => by simp [wt, wtC, depth]
  | set _ e => by simp [wt, wtC, depth]
  | seq p q => by
    have hp := wt_le K p; have hq := wt_le K q
    have ep : (K + 1) ^ depth p ≤ (K + 1) ^ max (depth p) (depth q) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have eq : (K + 1) ^ depth q ≤ (K + 1) ^ max (depth p) (depth q) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    simp only [wt, wtC, depth, Nat.add_mul]
    nlinarith
  | ite c p q => by
    have hp := wt_le K p; have hq := wt_le K q
    have ep : (K + 1) ^ depth p ≤ (K + 1) ^ max (depth p) (depth q) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have eq : (K + 1) ^ depth q ≤ (K + 1) ^ max (depth p) (depth q) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have e1 : 1 ≤ (K + 1) ^ max (depth p) (depth q) := Nat.one_le_pow _ _ (by omega)
    simp only [wt, wtC, depth, Nat.add_mul]
    nlinarith
  | loop n body => by
    have hb := wt_le K body
    simp only [wt, wtC, depth, pow_succ]
    have e1 : 1 ≤ (K + 1) ^ depth body := Nat.one_le_pow _ _ (by omega)
    set X := (K + 1) ^ depth body
    have e2 : K * (wt K body + 1) ≤ (K + 1) * (X * (wtC body + 1)) :=
      calc K * (wt K body + 1) ≤ (K + 1) * (wtC body * X + X) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = (K + 1) * (X * (wtC body + 1)) := by ring
    have e3 : n.nodes + 1 ≤ (n.nodes + 1) * (X * (K + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [show X * (K + 1) = (K + 1) * X by ring] at e3
    nlinarith
  | call P args _ => by
    have hP := wt_le K P
    have e1 : 1 ≤ (K + 1) ^ depth P := Nat.one_le_pow _ _ (by omega)
    simp only [wt, wtC, depth, Nat.add_mul]
    nlinarith

/-- The cost bound in closed form. -/
theorem cost_le_of_fuel' {K S : ℕ} (hS : 1 ≤ S) (P : Prog) (xs : List ℕ)
    (hx : ∀ x ∈ xs, x < 2 ^ S) (hl : P.maxLit < 2 ^ S) (hf : Fuel K S P (Store.ofList xs)) :
    P.cost xs ≤ wtC P * (K + 1) ^ depth P * (S * maxNodes P + 1) ^ 2 :=
  le_trans (cost_le_of_fuel hS P _ (ofList_lt hx) le_rfl hl hf).1
    (Nat.mul_le_mul_right _ (wt_le K P))

/-! **Fuel by parts** -/

variable {K S : ℕ} {σ : Store}

theorem fuel_seq {p q : Prog} (hp : Fuel K S p σ) (hq : Fuel K S q (p.run σ).1) :
    Fuel K S (seq p q) σ := ⟨hp, hq⟩

theorem fuel_set {i : ℕ} {e : Expr} (h : e.val σ < 2 ^ S) : Fuel K S (set i e) σ := h

theorem fuel_skip : Fuel K S skip σ := trivial

theorem fuel_ite {c : Expr} {p q : Prog} (hp : c.val σ ≠ 0 → Fuel K S p σ)
    (hq : c.val σ = 0 → Fuel K S q σ) : Fuel K S (ite c p q) σ := by
  show if c.val σ ≠ 0 then Fuel K S p σ else Fuel K S q σ
  by_cases h : c.val σ ≠ 0
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]; exact hp h
  · simp only [h, ↓reduceIte]; exact hq (by omega)

theorem fuel_loop {n : Expr} {body : Prog} (hK : n.val σ ≤ K)
    (hj : ∀ j < n.val σ, Fuel K S body ((fun s ↦ (body.run s).1)^[j] σ)) :
    Fuel K S (loop n body) σ := ⟨hK, hj⟩

/-- A loop whose body is the store map `f`. -/
theorem fuel_loop' {n : Expr} {body : Prog} (f : Store → Store) (hf : ∀ s, (body.run s).1 = f s)
    (hK : n.val σ ≤ K) (hj : ∀ j < n.val σ, Fuel K S body (f^[j] σ)) :
    Fuel K S (loop n body) σ := by
  have e : (fun s ↦ (body.run s).1) = f := funext hf
  exact ⟨hK, fun j h ↦ by rw [e]; exact hj j h⟩

theorem fuel_call {P : Prog} {args : List Expr} {dst : ℕ} (ha : ∀ e ∈ args, e.val σ < 2 ^ S)
    (hP : Fuel K S P (Store.ofList (args.map (·.val σ)))) : Fuel K S (call P args dst) σ :=
  ⟨ha, hP⟩

/-! **Programs of the shape `init; loop; finish`** -/

theorem run_init_loop {p q body : Prog} {e : Expr} {f : Store → Store}
    (hf : ∀ s, (body.run s).1 = f s) {σ τ : Store} (hτ : (p.run σ).1 = τ) :
    ((seq p (seq (loop e body) q)).run σ).1 = (q.run (f^[e.val τ] τ)).1 := by
  rw [run_seq, run_seq, run_loop, hτ, iter_fst _ f hf]

theorem eval_init_loop {p body : Prog} {e : Expr} {f : Store → Store}
    (hf : ∀ s, (body.run s).1 = f s) {xs : List ℕ} {τ : Store} (k : ℕ)
    (hτ : (p.run (Store.ofList xs)).1 = τ) :
    (seq p (seq (loop e body) (set 0 (.reg k)))).eval xs = (f^[e.val τ] τ) k := by
  unfold eval; rw [run_init_loop hf hτ, run_set]; dsimp only; rw [Function.update_self]; rfl

theorem fuel_init_loop {K S : ℕ} {p q body : Prog} {e : Expr} {f : Store → Store}
    (hf : ∀ s, (body.run s).1 = f s) {σ τ : Store} (hτ : (p.run σ).1 = τ) (hp : Fuel K S p σ)
    (hK : e.val τ ≤ K) (hb : ∀ j < e.val τ, Fuel K S body (f^[j] τ))
    (hq : Fuel K S q (f^[e.val τ] τ)) : Fuel K S (seq p (seq (loop e body) q)) σ := by
  refine fuel_seq hp (fuel_seq ?_ ?_)
  · rw [hτ]; exact fuel_loop' f hf hK hb
  · rw [run_loop, hτ, iter_fst _ f hf]; exact hq

end Prog

end Uniform

end
