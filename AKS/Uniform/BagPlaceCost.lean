module
/-
  # The Bag Placement Oracle: Costs of the Table Programs

  All registers stay below `2^(placeS k)`, `placeS k = 8 (k + 1)`: every value is at most
  `(k + 1) · placeW k`, `placeW k = 2^k + 2 · 2^(5k)` (`BagPlace.lean`: `bagF_le`, `bagA_le`, …,
  for `p.A ≤ 16`). Costs are counted in units of `placeU CP FP k`, the cost of one call of the
  table programs plus `smallCost (placeS k)`, which is polynomial in `k + 1`.

  Here: tools (`bp_ite`, `bp_loop`, `bp_tinyAll`), and `cardG_cost`, `cf_cost`, `fProg_cost`,
  `hProg_cost`, `topProg_cost`, `mProg_cost`, `stepProg_cost`.
-/

public import AKS.Uniform.BagPlaceDesc
public import AKS.Uniform.LPSCost

@[expose] public section

namespace Uniform

namespace BagPlace

/-! **Tools** -/

theorem bp_tiny {S₀ : ℕ} (hS : 2 ≤ S₀) {e : Expr} (h : e.nodes ≤ 100 ∧ e.maxLit ≤ 2) :
    e.Tiny S₀ :=
  ⟨h.1, lt_of_le_of_lt h.2 (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hS))⟩

theorem bp_tinyAll {S₀ : ℕ} (hS : 2 ≤ S₀) {args : List Expr}
    (h : args.all (fun e ↦ decide (e.nodes ≤ 100 ∧ e.maxLit ≤ 2)) = true) :
    ∀ e ∈ args, e.Tiny S₀ := fun e he ↦ bp_tiny hS (by
  have := List.all_eq_true.mp h e he
  simpa using this)

variable {S₀ : ℕ} {σ : Store}

/-- A conditional whose branches are bounded only when taken. -/
theorem bp_ite (hS : 1 ≤ S₀) (hσ : Bnd S₀ σ) {c : Expr} {p r : Prog} {A : ℕ} (hc : c.Tiny S₀)
    (hp : c.val σ ≠ 0 → (p.run σ).2 ≤ A ∧ Bnd S₀ (p.run σ).1)
    (hr : c.val σ = 0 → (r.run σ).2 ≤ A ∧ Bnd S₀ (r.run σ).1) :
    ((Prog.ite c p r).run σ).2 ≤ A + smallCost S₀ + 1 ∧ Bnd S₀ ((Prog.ite c p r).run σ).1 := by
  have := Expr.tiny_cost hS hσ hc
  rw [Prog.run_ite]
  by_cases h : c.val σ ≠ 0
  · rw [ite_eq_left h]; exact ⟨by have := (hp h).1; omega, (hp h).2⟩
  · rw [ite_eq_right h]
    have h' : c.val σ = 0 := by omega
    exact ⟨by have := (hr h').1; omega, (hr h').2⟩

theorem bp_iter (body : Prog) (P : ℕ → Store → Prop) (n c : ℕ)
    (h : ∀ j < n, ∀ s, P j s → Bnd S₀ s →
      (body.run s).2 ≤ c ∧ Bnd S₀ (body.run s).1 ∧ P (j + 1) (body.run s).1)
    (s : Store) (hs : P 0 s) (hb : Bnd S₀ s) :
    ∀ m ≤ n, (Prog.iter body.run m s).2 ≤ m * (c + 1) ∧ Bnd S₀ (Prog.iter body.run m s).1 ∧
      P m (Prog.iter body.run m s).1
  | 0, _ => ⟨by simp [Prog.iter], hb, hs⟩
  | m + 1, hm => by
    obtain ⟨c1, b1, p1⟩ := bp_iter body P n c h s hs hb m (by omega)
    obtain ⟨c2, b2, p2⟩ := h m (by omega) _ p1 b1
    refine ⟨?_, b2, p2⟩
    simp only [Prog.iter]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- A loop of `n.val σ ≤ N` passes, each bounded given an invariant indexed by the pass. -/
theorem bp_loop (hS : 1 ≤ S₀) (hσ : Bnd S₀ σ) {n : Expr} {body : Prog} (hn : n.Tiny S₀)
    (P : ℕ → Store → Prop) (hP : P 0 σ) {N c : ℕ} (hN : n.val σ ≤ N)
    (h : ∀ j < n.val σ, ∀ s, P j s → Bnd S₀ s →
      (body.run s).2 ≤ c ∧ Bnd S₀ (body.run s).1 ∧ P (j + 1) (body.run s).1) :
    ((Prog.loop n body).run σ).2 ≤ N * (c + 1) + smallCost S₀ + 1 ∧
      Bnd S₀ ((Prog.loop n body).run σ).1 := by
  obtain ⟨c1, b1, -⟩ := bp_iter body P _ c h σ hP hσ _ le_rfl
  have h2 := Expr.tiny_cost hS hσ hn
  have h3 : n.val σ * (c + 1) ≤ N * (c + 1) := Nat.mul_le_mul_right _ hN
  rw [Prog.run_loop]
  exact ⟨by dsimp only; omega, b1⟩

theorem bnd_ofList {xs : List ℕ} (h : ∀ x ∈ xs, x < 2 ^ S₀) : Bnd S₀ (Store.ofList xs) :=
  ofList_lt h

/-! **Sizes** -/

/-- The register width. -/
def placeS (k : ℕ) : ℕ := 8 * (k + 1)

/-- A bound on every table entry. -/
def placeW (k : ℕ) : ℕ := 2 ^ k + 2 * 2 ^ (5 * k)

theorem placeW_bound (k : ℕ) : (k + 1) * placeW k < 2 ^ placeS k := by
  have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (k + 1) * placeW k ≤ 2 ^ k * (3 * 2 ^ (5 * k)) :=
    Nat.mul_le_mul h1 (by unfold placeW; omega)
  have h4 : 2 ^ k * 2 ^ (5 * k) * 2 ^ 8 ≤ 2 ^ placeS k := by
    rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold placeS; omega)
  have h5 : 0 < 2 ^ k * 2 ^ (5 * k) := by positivity
  nlinarith

theorem lt_placeS {k x : ℕ} (h : x ≤ (k + 1) * placeW k) : x < 2 ^ placeS k :=
  lt_of_le_of_lt h (placeW_bound k)

theorem le_placeW {k x : ℕ} (h : x ≤ placeW k) : x ≤ (k + 1) * placeW k :=
  h.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem two_le_placeS (k : ℕ) : 2 ≤ placeS k := by unfold placeS; omega

theorem small_lt {k x : ℕ} (h : x ≤ 3 * k + 3) : x < 2 ^ placeS k := by
  apply lt_placeS
  have : 3 ≤ placeW k := by
    unfold placeW; have := Nat.one_le_two_pow (n := k); have := Nat.one_le_two_pow (n := 5 * k); omega
  nlinarith

theorem pow_le_placeW (k : ℕ) : 2 ^ k ≤ placeW k := Nat.le_add_right _ _

theorem pow5_le_placeW (k : ℕ) : 2 ^ (5 * k) ≤ placeW k :=
  (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_add_left _ _)

theorem sum_le_placeW (k : ℕ) : 2 ^ k + 2 ^ (5 * k) ≤ placeW k :=
  Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by norm_num)) _

variable {p : Params} (hA : p.A ≤ 16)

theorem card_lt (k u l : ℕ) : bagCard p k u l < 2 ^ placeS k :=
  lt_placeS (le_placeW ((bagCard_le_pow u l).trans (pow_le_placeW k)))

include hA in
theorem bagF_lt (k u l : ℕ) : bagF p k u l < 2 ^ placeS k :=
  lt_placeS (le_placeW ((bagF_le hA u l).trans (pow5_le_placeW k)))

include hA in
theorem bagM_lt (k t l : ℕ) : bagM p k t l < 2 ^ placeS k :=
  lt_placeS (le_placeW ((bagM_le hA t l).trans (sum_le_placeW k)))

/-! **Costs** -/

variable (CP : CardProg p) (FP : FringeProg p)

/-- One unit of cost: a call of each table program, and one small expression. -/
def placeU (k : ℕ) : ℕ := CP.c * (k + 1) ^ CP.d + FP.c * (k + 1) ^ FP.d + smallCost (placeS k)

theorem one_le_placeU (k : ℕ) : 1 ≤ placeU CP FP k := by
  have : 1 ≤ smallCost (placeS k) := Nat.one_le_iff_ne_zero.mpr (by unfold smallCost; positivity)
  unfold placeU; omega

theorem sc_le_placeU (k : ℕ) : smallCost (placeS k) ≤ placeU CP FP k := by unfold placeU; omega

theorem cardG_run {k u l : ℕ} (hu : u ≤ 3 * k + 3) (hl : l ≤ k + 1) :
    ((cardGProg CP.prog).run (Store.ofList [k, u, l])).2 ≤ 6 * placeU CP FP k := by
  have hS := two_le_placeS k
  have hb : Bnd (placeS k) (Store.ofList [k, u, l]) := bnd_ofList (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) <;> exact small_lt (by omega))
  have hsc := sc_le_placeU CP FP k
  have h1 := one_le_placeU CP FP k
  have hU : placeU CP FP k = CP.c * (k + 1) ^ CP.d + FP.c * (k + 1) ^ FP.d + smallCost (placeS k) :=
    rfl
  have := bp_ite (by omega) hb (p := .set 0 (.lit 0)) (r := .call CP.prog args3 0)
    (A := CP.c * (k + 1) ^ CP.d + 3 * smallCost (placeS k) + 1)
    (c := .lt (.reg 0) (.reg 2)) (bp_tiny hS (by decide))
    (fun _ ↦ by
      have := set_step (i := 0) (by omega) hb (bp_tiny hS (e := .lit 0) (by decide))
        (by simp only [Expr.val]; positivity)
      exact ⟨by omega, this.2⟩)
    (fun hc ↦ by
      have hlk : l ≤ k := by
        simp only [Expr.val, Store.ofList] at hc; simp at hc; omega
      have := call_step (by omega) hb (P := CP.prog) (args := args3) (dst := 0)
        (bp_tinyAll hS (by decide)) (CP.cost_le hu hlk)
        (by rw [show args3.map (·.val (Store.ofList [k, u, l])) = [k, u, l] from rfl, CP.eval_eq]
            exact card_lt k u l)
      exact this)
  unfold cardGProg
  omega

theorem bnd3 {S a b c : ℕ} (ha : a < 2 ^ S) (hb : b < 2 ^ S) (hc : c < 2 ^ S) :
    Bnd S (Store.ofList [a, b, c]) := bnd_ofList (by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl) <;> assumption)

theorem map_regs4 (s : Store) :
    ([.reg 0, .reg 1, .reg 2, .reg 3] : List Expr).map (·.val s) = [s 0, s 1, s 2, s 3] := rfl

theorem map_args3 (s : Store) : args3.map (·.val s) = [s 0, s 1, s 2] := rfl

include hA in
theorem cf_run {k u l : ℕ} (hu : u ≤ 3 * k + 3) (hl : l ≤ k + 1) :
    ((cfProg CP.prog FP.prog).run (Store.ofList [k, u, l])).2 ≤ 16 * placeU CP FP k ∧
      Bnd (placeS k) ((cfProg CP.prog FP.prog).run (Store.ofList [k, u, l])).1 := by
  have hS := two_le_placeS k
  have hb : Bnd (placeS k) (Store.ofList [k, u, l]) :=
    bnd3 (small_lt (by omega)) (small_lt hu) (small_lt (by omega))
  have hU : placeU CP FP k = CP.c * (k + 1) ^ CP.d + FP.c * (k + 1) ^ FP.d + smallCost (placeS k) :=
    rfl
  have h1 := one_le_placeU CP FP k
  have c1 := call_step (by omega) hb (P := cardGProg CP.prog) (args := args3) (dst := 3)
    (C := 6 * placeU CP FP k) (bp_tinyAll hS (by decide)) (cardG_run CP FP (k := k) hu hl)
    (by rw [map_args3]; exact (cardGProg_eval CP k u l).symm ▸ card_lt k u l)
  set σ₁ := ((Prog.call (cardGProg CP.prog) args3 3).run (Store.ofList [k, u, l])).1 with hσ₁
  have e : ([.reg 0, .reg 1, .reg 2, .reg 3] : List Expr).map (·.val σ₁) =
      [k, u, l, bagCard p k u l] := by
    rw [map_regs4]; simp [hσ₁, Prog.run_call', map_args3, cardGProg_eval, Store.ofList]
  have c2 := call_step (by omega) c1.2 (P := FP.prog) (args := [.reg 0, .reg 1, .reg 2, .reg 3])
    (dst := 4) (C := FP.c * (k + 1) ^ FP.d) (bp_tinyAll hS (by decide))
    (by rw [e]; exact FP.cost_le hu hl (bagCard_le_pow u l))
    (by rw [e, FP.eval_eq]; exact bagF_lt hA k u l)
  rw [cfProg, Prog.run_seq, ← hσ₁]
  refine ⟨?_, c2.2⟩
  have := c1.1; have := c2.1
  simp only [args3, List.length_cons, List.length_nil] at *
  omega

include hA in
/-- `fProg`, `hProg`, `topProg`: `cfProg` and one assignment. -/
theorem cfSet_run {k u l : ℕ} (hu : u ≤ 3 * k + 3) (hl : l ≤ k + 1) {e : Expr}
    (he : e.nodes ≤ 100 ∧ e.maxLit ≤ 2)
    (hv : ∀ s : Store, Bnd (placeS k) s → e.val s < 2 ^ placeS k) :
    ((Prog.seq (cfProg CP.prog FP.prog) (.set 0 e)).run (Store.ofList [k, u, l])).2 ≤
      18 * placeU CP FP k := by
  have c := cf_run hA CP FP hu hl
  have c2 := set_step (i := 0) (by have := two_le_placeS k; omega) c.2
    (bp_tiny (two_le_placeS k) he) (hv _ c.2)
  have := sc_le_placeU CP FP k
  have := c.1; have := c2.1; have := one_le_placeU CP FP k
  rw [Prog.run_seq]; dsimp only; omega

include hA in
theorem fProg_cost {k u l : ℕ} (hu : u ≤ 3 * k + 3) (hl : l ≤ k + 1) :
    (fProg CP.prog FP.prog).cost [k, u, l] ≤ 18 * placeU CP FP k :=
  cfSet_run hA CP FP hu hl (by decide) fun _ h ↦ h 4

include hA in
theorem hProg_cost {k u l : ℕ} (hu : u ≤ 3 * k + 3) (hl : l ≤ k + 1) :
    (hProg CP.prog FP.prog).cost [k, u, l] ≤ 18 * placeU CP FP k :=
  cfSet_run hA CP FP hu hl (by decide) fun s h ↦ by
    have := h 3; simp only [hE, Expr.val]
    exact lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.div_le_self _ _)) this

include hA in
theorem topProg_cost {k u l : ℕ} (hu : u ≤ 3 * k + 3) (hl : l ≤ k + 1) :
    (topProg CP.prog FP.prog).cost [k, u, l] ≤ 18 * placeU CP FP k :=
  cfSet_run hA CP FP hu hl (by decide) fun s h ↦ by
    have := h 3; simp only [hE, Expr.val]
    exact lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) this

end BagPlace

end Uniform

end
