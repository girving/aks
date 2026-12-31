module
/-
  # Costs of the Bag Table Programs

  On stores whose registers stay below `2^S₀` (`Bnd`), step by step as in `LPSCost.lean`:
  `ipowProg_cost`, `capNumProg_cost`, `capDenProg_cost`, `fringeProg_cost`, `sepTestProg_cost`,
  each a polynomial of degree `3` in `S₀`. With `S₀ = 64 (k + 1)`, `fringeProg_cost_poly` and
  `sepTestProg_cost_poly` bound the costs by `2 · 10^13 (k + 1)^3` for stages `t ≤ 3k + 3`.
-/

public import AKS.Uniform.BagTables
public import AKS.Uniform.LPSCost

@[expose] public section

namespace Uniform

variable {S₀ : ℕ} {σ : Store}

theorem lit_lt (hS : 11 ≤ S₀) {c : ℕ} (hc : c ≤ 1225) : c < 2 ^ S₀ :=
  lt_of_le_of_lt hc (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hS))

theorem tiny_of (hS : 11 ≤ S₀) {e : Expr} (hn : e.nodes ≤ 100) (hl : e.maxLit ≤ 1225) :
    e.Tiny S₀ :=
  ⟨hn, lit_lt hS hl⟩

/-- A loop: `N` passes of at most `c` each, and the store after the last pass is bounded. -/
theorem loop_step (hS : 1 ≤ S₀) (hσ : Bnd S₀ σ) {n : Expr} {body : Prog} {f : Store → Store}
    (hf : ∀ s, (body.run s).1 = f s) (hn : n.Tiny S₀) {N c : ℕ} (hN : n.val σ ≤ N)
    (hb : ∀ j < n.val σ, (body.run (f^[j] σ)).2 ≤ c) (hB : Bnd S₀ (f^[n.val σ] σ)) :
    ((Prog.loop n body).run σ).2 ≤ N * (c + 1) + smallCost S₀ + 1 ∧
      Bnd S₀ ((Prog.loop n body).run σ).1 := by
  have h1 := Prog.iter_cost_le_of _ f hf c (n.val σ) σ hb
  have h2 := Expr.tiny_cost hS hσ hn
  have h3 : n.val σ * (c + 1) ≤ N * (c + 1) := Nat.mul_le_mul_right _ hN
  rw [Prog.run_loop]
  refine ⟨by dsimp only; omega, ?_⟩
  dsimp only
  rw [Prog.iter_fst _ f hf]; exact hB

theorem pow_le_two_pow (a c : ℕ) (h : a ≤ 2 ^ c) (t : ℕ) : a ^ t ≤ 2 ^ (c * t) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left h t

theorem capNum_le (k t l : ℕ) : capNum k t l ≤ 2 ^ (k + 8 * t + 6 * l) := by
  unfold capNum
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (pow_le_two_pow 182 8 (by norm_num) t))
    (pow_le_two_pow 35 6 (by norm_num) l)

theorem capDen_le (t l : ℕ) : capDen t l ≤ 2 ^ (10 * t + 2 * l) := by
  unfold capDen; rw [pow_add]
  exact Nat.mul_le_mul (pow_le_two_pow 625 10 (by norm_num) t) (pow_le_two_pow 4 2 (by norm_num) l)

theorem two_pow_lt {x : ℕ} (h : x < S₀) : 2 ^ x < 2 ^ S₀ := Nat.pow_lt_pow_right (by norm_num) h

/-! **Powers** -/

/-- The cost bound of `ipowProg`. -/
def ipowCost (S₀ : ℕ) : ℕ := S₀ * (smallCost S₀ + 1 + 1) + 3 * smallCost S₀ + 3

theorem ipowProg_cost {b e : ℕ} (hS : 11 ≤ S₀) (hb : b < 2 ^ S₀) (hb1 : 1 ≤ b)
    (hbe : b ^ e < 2 ^ S₀) (he : e ≤ S₀) : ipowProg.cost [b, e] ≤ ipowCost S₀ := by
  have hS1 : 1 ≤ S₀ := by omega
  have he' : e < 2 ^ S₀ := lt_of_le_of_lt he Nat.lt_two_pow_self
  have hpow : ∀ j ≤ e, b ^ j < 2 ^ S₀ := fun j hj ↦
    lt_of_le_of_lt (Nat.pow_le_pow_right hb1 hj) hbe
  have b0 : Bnd S₀ (Store.ofList [b, e]) := ofList_lt (by simp [hb, he'])
  have c1 := set_step hS1 b0 (i := 2) (e := .lit 1) (tiny_of hS (by decide) (by decide))
    (show 1 < 2 ^ S₀ from lit_lt hS (by norm_num))
  have g0 : ((Prog.set 2 (.lit 1)).run (Store.ofList [b, e])).1 0 = b := rfl
  have g1 : ((Prog.set 2 (.lit 1)).run (Store.ofList [b, e])).1 1 = e := rfl
  have g2 : ((Prog.set 2 (.lit 1)).run (Store.ofList [b, e])).1 2 = 1 := rfl
  have hB : ∀ j ≤ e, Bnd S₀ (ipowStep^[j] ((Prog.set 2 (.lit 1)).run (Store.ofList [b, e])).1) :=
    fun j hj i ↦ by
      by_cases hi : i = 2
      · subst hi; rw [ipowStep_iter, g2, g0, Nat.one_mul]; exact hpow j hj
      · rw [ipowStep_iter_ne _ hi]; exact c1.2 i
  have c2 := loop_step hS1 c1.2 (n := .reg 1) (body := .set 2 (.mul (.reg 2) (.reg 0))) ipow_body
    (tiny_reg 1) (N := S₀) (c := smallCost S₀ + 1) (by show ((Prog.set 2 (.lit 1)).run (Store.ofList [b, e])).1 1 ≤ S₀; omega)
    (fun j hj ↦ by
      have hj' : j < e := hj
      refine (set_step hS1 (hB j (by omega)) (tiny_of hS (by decide) (by decide)) ?_).1
      show (ipowStep^[j] _) 2 * (ipowStep^[j] _) 0 < 2 ^ S₀
      rw [ipowStep_iter, ipowStep_iter_ne _ (by omega), g2, g0, Nat.one_mul, ← pow_succ]
      exact hpow _ hj')
    (hB e le_rfl)
  have c3 := set_step hS1 c2.2 (i := 0) (e := .reg 2) (tiny_reg 2) (c2.2 2)
  have h := seq_step c1 (seq_step c2 c3)
  exact le_trans h.1 (by unfold ipowCost; omega)

/-- `b^e` into register `dst`, for a literal `b` and a register holding `e`. -/
theorem ipow_call (hS : 11 ≤ S₀) (hσ : Bnd S₀ σ) {b i e : ℕ} (dst : ℕ) (hb : b ≤ 1225)
    (hb1 : 1 ≤ b) (hi : σ i = e) (hbe : b ^ e < 2 ^ S₀) (he : e ≤ S₀) :
    ((Prog.call ipowProg [.lit b, .reg i] dst).run σ).2 ≤ ipowCost S₀ + 2 * smallCost S₀ + 1 ∧
      Bnd S₀ ((Prog.call ipowProg [.lit b, .reg i] dst).run σ).1 ∧
      ((Prog.call ipowProg [.lit b, .reg i] dst).run σ).1 dst = b ^ e := by
  have hm : [Expr.lit b, Expr.reg i].map (·.val σ) = [b, e] := by simp [Expr.val, hi]
  have c := call_step (by omega) hσ (P := ipowProg) (args := [.lit b, .reg i]) (dst := dst)
    (C := ipowCost S₀) (tiny_cons (tiny_of hS (by simp [Expr.nodes]) (show (Expr.lit b).maxLit ≤ 1225 from hb))
      (tiny_cons (tiny_reg i) tiny_nil))
    (by rw [hm]; exact ipowProg_cost hS (lit_lt hS hb) hb1 hbe he)
    (by rw [hm, ipowProg_eval]; exact hbe)
  simp only [List.length_cons, List.length_nil] at c
  exact ⟨by omega, c.2, by rw [call_fst_self, hm, ipowProg_eval]⟩

/-! **Capacities** -/

def capNumCost (S₀ : ℕ) : ℕ :=
  ipowCost S₀ + 2 * smallCost S₀ + 1 + (ipowCost S₀ + 2 * smallCost S₀ + 1 +
    (ipowCost S₀ + 2 * smallCost S₀ + 1 + (smallCost S₀ + 1)))

def capDenCost (S₀ : ℕ) : ℕ :=
  ipowCost S₀ + 2 * smallCost S₀ + 1 + (ipowCost S₀ + 2 * smallCost S₀ + 1 + (smallCost S₀ + 1))

theorem capNumProg_cost {k t l : ℕ} (hS : 11 ≤ S₀) (h : k + 8 * t + 6 * l < S₀) :
    capNumProg.cost [k, t, l] ≤ capNumCost S₀ ∧
      Bnd S₀ (capNumProg.run (Store.ofList [k, t, l])).1 := by
  have h2 : S₀ < 2 ^ S₀ := Nat.lt_two_pow_self
  have b0 : Bnd S₀ (Store.ofList [k, t, l]) := ofList_lt (by simp; omega)
  have c1 := ipow_call hS b0 3 (b := 2) (i := 0) (e := k) (by norm_num) (by norm_num) rfl
    (two_pow_lt (by omega)) (by omega)
  have c2 := ipow_call hS c1.2.1 4 (b := 182) (i := 1) (e := t) (by norm_num) (by norm_num)
    (by rw [call_fst_ne (by omega)]; rfl)
    (lt_of_le_of_lt (pow_le_two_pow 182 8 (by norm_num) t) (two_pow_lt (by omega))) (by omega)
  have c3 := ipow_call hS c2.2.1 5 (b := 35) (i := 2) (e := l) (by norm_num) (by norm_num)
    (by rw [call_fst_ne (by omega), call_fst_ne (by omega)]; rfl)
    (lt_of_le_of_lt (pow_le_two_pow 35 6 (by norm_num) l) (two_pow_lt (by omega))) (by omega)
  have c4 := set_step (by omega) c3.2.1 (i := 0) (e := .mul (.mul (.reg 3) (.reg 4)) (.reg 5))
    (tiny_of hS (by decide) (by decide)) (by
      simp only [Expr.val]
      rw [call_fst_ne (j := 3) (dst := 5) (by omega), call_fst_ne (j := 3) (dst := 4) (by omega),
        c1.2.2, call_fst_ne (j := 4) (dst := 5) (by omega), c2.2.2, c3.2.2]
      exact lt_of_le_of_lt (capNum_le k t l) (two_pow_lt h))
  have h := seq_step ⟨c1.1, c1.2.1⟩ (seq_step ⟨c2.1, c2.2.1⟩ (seq_step ⟨c3.1, c3.2.1⟩ c4))
  exact ⟨le_trans h.1 (by unfold capNumCost; omega), h.2⟩

theorem capDenProg_cost {t l : ℕ} (hS : 11 ≤ S₀) (h : 10 * t + 2 * l < S₀) :
    capDenProg.cost [t, l] ≤ capDenCost S₀ ∧ Bnd S₀ (capDenProg.run (Store.ofList [t, l])).1 := by
  have h2 : S₀ < 2 ^ S₀ := Nat.lt_two_pow_self
  have b0 : Bnd S₀ (Store.ofList [t, l]) := ofList_lt (by simp; omega)
  have c1 := ipow_call hS b0 2 (b := 625) (i := 0) (e := t) (by norm_num) (by norm_num) rfl
    (lt_of_le_of_lt (pow_le_two_pow 625 10 (by norm_num) t) (two_pow_lt (by omega))) (by omega)
  have c2 := ipow_call hS c1.2.1 3 (b := 4) (i := 1) (e := l) (by norm_num) (by norm_num)
    (by rw [call_fst_ne (by omega)]; rfl)
    (lt_of_le_of_lt (pow_le_two_pow 4 2 (by norm_num) l) (two_pow_lt (by omega))) (by omega)
  have c3 := set_step (by omega) c2.2.1 (i := 0) (e := .mul (.reg 2) (.reg 3))
    (tiny_of hS (by decide) (by decide)) (by
      simp only [Expr.val]
      rw [call_fst_ne (j := 2) (dst := 3) (by omega), c1.2.2, c2.2.2]
      exact lt_of_le_of_lt (capDen_le t l) (two_pow_lt h))
  have h := seq_step ⟨c1.1, c1.2.1⟩ (seq_step ⟨c2.1, c2.2.1⟩ c3)
  exact ⟨le_trans h.1 (by unfold capDenCost; omega), h.2⟩

/-- `capNum k t l` into register `dst`, from arguments with those values. -/
theorem capNum_call (hS : 11 ≤ S₀) (hσ : Bnd S₀ σ) {k t l : ℕ} {args : List Expr} (dst : ℕ)
    (ha : ∀ e ∈ args, e.Tiny S₀) (hm : args.map (·.val σ) = [k, t, l])
    (h : k + 8 * t + 6 * l < S₀) :
    ((Prog.call capNumProg args dst).run σ).2 ≤ capNumCost S₀ + args.length * smallCost S₀ + 1 ∧
      Bnd S₀ ((Prog.call capNumProg args dst).run σ).1 ∧
      ((Prog.call capNumProg args dst).run σ).1 dst = capNum k t l := by
  have c := capNumProg_cost hS h
  have d := call_step (by omega) hσ (P := capNumProg) (args := args) (dst := dst)
    (C := capNumCost S₀) ha (by rw [hm]; exact c.1) (by rw [hm]; exact c.2 0)
  exact ⟨d.1, d.2, by rw [call_fst_self, hm, capNumProg_eval]⟩

/-- `capDen t l` into register `dst`, from arguments with those values. -/
theorem capDen_call (hS : 11 ≤ S₀) (hσ : Bnd S₀ σ) {t l : ℕ} {args : List Expr} (dst : ℕ)
    (ha : ∀ e ∈ args, e.Tiny S₀) (hm : args.map (·.val σ) = [t, l]) (h : 10 * t + 2 * l < S₀) :
    ((Prog.call capDenProg args dst).run σ).2 ≤ capDenCost S₀ + args.length * smallCost S₀ + 1 ∧
      Bnd S₀ ((Prog.call capDenProg args dst).run σ).1 ∧
      ((Prog.call capDenProg args dst).run σ).1 dst = capDen t l := by
  have c := capDenProg_cost hS h
  have d := call_step (by omega) hσ (P := capDenProg) (args := args) (dst := dst)
    (C := capDenCost S₀) ha (by rw [hm]; exact c.1) (by rw [hm]; exact c.2 0)
  exact ⟨d.1, d.2, by rw [call_fst_self, hm, capDenProg_eval]⟩

theorem tiny_regs3 : ∀ e ∈ [Expr.reg 0, .reg 1, .reg 2], e.Tiny S₀ :=
  tiny_cons (tiny_reg 0) (tiny_cons (tiny_reg 1) (tiny_cons (tiny_reg 2) tiny_nil))

theorem tiny_regs12 : ∀ e ∈ [Expr.reg 1, .reg 2], e.Tiny S₀ :=
  tiny_cons (tiny_reg 1) (tiny_cons (tiny_reg 2) tiny_nil)

/-! **Fringe and separator test** -/

theorem ite_01_le {p : Prop} [Decidable p] : (if p then 1 else 0 : ℕ) ≤ 1 := by split <;> omega


/-- The cost of the two capacity calls and one assignment. -/
def capCost (S₀ : ℕ) : ℕ :=
  capNumCost S₀ + 3 * smallCost S₀ + 1 + (capDenCost S₀ + 2 * smallCost S₀ + 1 + (smallCost S₀ + 1))

/-- The two capacity calls of `fringeProg` and `sepTestProg` on inputs `k, t, l, s`, then
    `set 0 e` for an `e` whose value is at most register `4` or `1`. -/
theorem cap_seq (hS : 11 ≤ S₀) {k t l s : ℕ} (h : k + 10 * t + 6 * l < S₀) (hs : s < 2 ^ S₀)
    {e : Expr} (he : e.Tiny S₀)
    (hv : ∀ τ : Store, Bnd S₀ τ → e.val τ < 2 ^ S₀) :
    ((Prog.seq (.call capNumProg [.reg 0, .reg 1, .reg 2] 4)
      (.seq (.call capDenProg [.reg 1, .reg 2] 5) (.set 0 e))).run
        (Store.ofList [k, t, l, s])).2 ≤ capCost S₀ ∧
    Bnd S₀ ((Prog.seq (.call capNumProg [.reg 0, .reg 1, .reg 2] 4)
      (.seq (.call capDenProg [.reg 1, .reg 2] 5) (.set 0 e))).run
        (Store.ofList [k, t, l, s])).1 := by
  have h2 : S₀ < 2 ^ S₀ := Nat.lt_two_pow_self
  have b0 : Bnd S₀ (Store.ofList [k, t, l, s]) := ofList_lt (by simp; omega)
  have c1 := capNum_call hS b0 4 (k := k) (t := t) (l := l) tiny_regs3 rfl (by omega)
  have c2 := capDen_call hS c1.2.1 5 (t := t) (l := l) tiny_regs12
    (by
      simp only [List.map_cons, List.map_nil, Expr.val]
      rw [call_fst_ne (j := 1) (dst := 4) (by omega), call_fst_ne (j := 2) (dst := 4) (by omega)]
      rfl) (by omega)
  have c3 := set_step (by omega) c2.2.1 (i := 0) he (hv _ c2.2.1)
  have h := seq_step ⟨c1.1, c1.2.1⟩ (seq_step ⟨c2.1, c2.2.1⟩ c3)
  simp only [List.length_cons, List.length_nil] at h
  exact ⟨le_trans h.1 (by unfold capCost; omega), h.2⟩

def fringeCost (S₀ : ℕ) : ℕ := capCost S₀ + smallCost S₀ + 1 + smallCost S₀ + 1

theorem fringeProg_cost {k t l s : ℕ} (hS : 11 ≤ S₀) (h : k + 10 * t + 6 * l < S₀)
    (hs : s < 2 ^ S₀) :
    fringeProg.cost [k, t, l, s] ≤ fringeCost S₀ ∧ fringeProg.eval [k, t, l, s] < 2 ^ S₀ := by
  have hS1 : 1 ≤ S₀ := by omega
  have h2 : S₀ < 2 ^ S₀ := Nat.lt_two_pow_self
  have b0 : Bnd S₀ (Store.ofList [k, t, l, s]) := ofList_lt (by simp; omega)
  have inner := cap_seq hS h hs (e := .div (.reg 4) (.mul (.lit 202) (.reg 5)))
    (tiny_of hS (by decide) (by decide))
    (fun τ hτ ↦ lt_of_le_of_lt (Nat.div_le_self _ _) (hτ 4))
  have half := set_step hS1 b0 (i := 0) (e := .div (.reg 3) (.lit 2))
    (tiny_of hS (by decide) (by decide)) (lt_of_le_of_lt (Nat.div_le_self _ _) (b0 3))
  have zero := set_step hS1 b0 (i := 0) (e := .lit 0)
    (tiny_of hS (by decide) (by decide)) (by show 0 < 2 ^ S₀; positivity)
  have i2 := ite_step hS1 b0 (c := .lt (.reg 0) (.add (.reg 2) (.lit 2)))
    (tiny_of hS (by decide) (by decide)) ⟨le_trans half.1 (by unfold capCost; omega), half.2⟩
    inner
  have i1 := ite_step hS1 b0 (c := .eq (.reg 2) (.lit 0)) (tiny_of hS (by decide) (by decide))
    ⟨le_trans zero.1 (by unfold capCost; omega), zero.2⟩ i2
  exact ⟨le_trans i1.1 (by unfold fringeCost; omega), i1.2 0⟩

theorem sepTestProg_cost {k t l s : ℕ} (hS : 11 ≤ S₀) (h : k + 10 * t + 6 * l < S₀)
    (hs : s < 2 ^ S₀) : sepTestProg.cost [k, t, l, s] ≤ capCost S₀ :=
  (cap_seq hS h hs (e := .lt (.mul (.mul (.lit 2) (.div (.reg 3) (.lit 2))) (.reg 5))
    (.add (.reg 4) (.lit 1))) (tiny_of hS (by decide) (by decide))
    (fun _ _ ↦ lt_of_le_of_lt (by simp only [Expr.val]; exact ite_01_le) (lit_lt hS (c := 1)
      (by norm_num)))).1

/-! **Polynomial bounds** -/

theorem smallCost_le (S₀ : ℕ) : smallCost S₀ ≤ 10 ^ 6 * (S₀ + 1) ^ 3 ∧
    S₀ * smallCost S₀ ≤ 10 ^ 6 * (S₀ + 1) ^ 3 ∧ S₀ + 1 ≤ (S₀ + 1) ^ 3 := by
  have h1 : (S₀ + 1) ^ 2 ≤ (S₀ + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : S₀ * (S₀ + 1) ^ 2 ≤ (S₀ + 1) ^ 3 := by
    rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (by omega)
  have h3 : (S₀ + 1) ^ 1 ≤ (S₀ + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold smallCost
  refine ⟨Nat.mul_le_mul_left _ h1, ?_, by rw [pow_one] at h3; exact h3⟩
  rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ h2

theorem fringeCost_le (S₀ : ℕ) : fringeCost S₀ ≤ 6 * 10 ^ 7 * (S₀ + 1) ^ 3 := by
  obtain ⟨h1, h2, h3⟩ := smallCost_le S₀
  have e : S₀ * (smallCost S₀ + 1 + 1) = S₀ * smallCost S₀ + 2 * S₀ := by ring
  unfold fringeCost capCost capNumCost capDenCost ipowCost
  rw [e]
  omega

theorem capCost_le (S₀ : ℕ) : capCost S₀ ≤ 6 * 10 ^ 7 * (S₀ + 1) ^ 3 :=
  le_trans (by unfold fringeCost; omega) (fringeCost_le S₀)

/-- `(64 (k + 1) + 1)^3 ≤ 65^3 (k + 1)^3`. -/
theorem cube_le (k : ℕ) : (64 * (k + 1) + 1) ^ 3 ≤ 274625 * (k + 1) ^ 3 := by
  calc (64 * (k + 1) + 1) ^ 3 ≤ (65 * (k + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 274625 * (k + 1) ^ 3 := by rw [mul_pow]; norm_num

/-- The hypotheses of the cost lemmas at `S₀ = 64 (k + 1)`, for stages `t ≤ 3k + 3` and levels
    `l ≤ k + 1`. -/
theorem small_regime {k t l : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k + 1) :
    11 ≤ 64 * (k + 1) ∧ k + 10 * t + 6 * l < 64 * (k + 1) := ⟨by omega, by omega⟩

theorem fringeProg_cost_poly {k t l s : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k + 1)
    (hs : s ≤ 2 ^ k) : fringeProg.cost [k, t, l, s] ≤ 2 * 10 ^ 13 * (k + 1) ^ 3 := by
  obtain ⟨hS, h⟩ := small_regime ht hl
  have hs' : s < 2 ^ (64 * (k + 1)) := lt_of_le_of_lt hs (two_pow_lt (by omega))
  have c := (fringeProg_cost hS h hs').1
  have := fringeCost_le (64 * (k + 1))
  have := cube_le k
  omega

theorem sepTestProg_cost_poly {k t l s : ℕ} (ht : t ≤ 3 * k + 3) (hl : l ≤ k + 1)
    (hs : s ≤ 2 ^ k) : sepTestProg.cost [k, t, l, s] ≤ 2 * 10 ^ 13 * (k + 1) ^ 3 := by
  obtain ⟨hS, h⟩ := small_regime ht hl
  have hs' : s < 2 ^ (64 * (k + 1)) := lt_of_le_of_lt hs (two_pow_lt (by omega))
  have c := sepTestProg_cost hS h hs'
  have := capCost_le (64 * (k + 1))
  have := cube_le k
  omega

end Uniform

end
