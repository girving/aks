module
/-
  # The Cost of the LPS Column Map

  `colProg_cost`: on inputs below `2^S₀`, `colProg L` costs at most `colCost S₀ L.length`,
  a polynomial of degree `3` in `S₀`. Proved step by step on stores whose registers stay
  below `2^S₀` (`Bnd`).
-/
public import AKS.Uniform.LPSProg

@[expose] public section

namespace Uniform

open LPS

/-- Every register is below `2^S₀`. -/
def Bnd (S₀ : ℕ) (σ : Store) : Prop := ∀ j, σ j < 2 ^ S₀

variable {S₀ : ℕ} {σ : Store}

/-- An expression of at most `100` nodes whose literals are below `2^S₀`. -/
def Expr.Tiny (S₀ : ℕ) (e : Expr) : Prop := e.nodes ≤ 100 ∧ e.maxLit < 2 ^ S₀

theorem Expr.tiny_cost (hS : 1 ≤ S₀) (hσ : Bnd S₀ σ) {e : Expr} (he : e.Tiny S₀) :
    e.cost σ ≤ smallCost S₀ := by
  have h := Expr.cost_le_uniform hS hσ e he.2
  have h2 : e.nodes * (S₀ * e.nodes + 1) ^ 2 ≤ 100 * (S₀ * 100 + 1) ^ 2 :=
    Nat.mul_le_mul he.1 (Nat.pow_le_pow_left (by nlinarith [he.1]) 2)
  have h3 : 100 * (S₀ * 100 + 1) ^ 2 ≤ 10 ^ 6 * (S₀ + 1) ^ 2 := by nlinarith
  unfold smallCost; omega

theorem tiny_args_cost (hS : 1 ≤ S₀) (hσ : Bnd S₀ σ) :
    ∀ args : List Expr, (∀ e ∈ args, e.Tiny S₀) →
      (args.map (·.cost σ)).sum ≤ args.length * smallCost S₀
  | [], _ => by simp
  | e :: args, h => by
    have h1 := Expr.tiny_cost hS hσ (h e List.mem_cons_self)
    have h2 := tiny_args_cost hS hσ args fun e he ↦ h e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

theorem Bnd.update (hσ : Bnd S₀ σ) {x : ℕ} (hx : x < 2 ^ S₀) (i : ℕ) :
    Bnd S₀ (Function.update σ i x) := update_lt hσ hx i

/-- A call: its cost, and its result keeps the store bounded. -/
theorem call_step (hS : 1 ≤ S₀) (hσ : Bnd S₀ σ) {P : Prog} {args : List Expr} {dst C : ℕ}
    (ha : ∀ e ∈ args, e.Tiny S₀) (hP : P.cost (args.map (·.val σ)) ≤ C)
    (hv : P.eval (args.map (·.val σ)) < 2 ^ S₀) :
    ((Prog.call P args dst).run σ).2 ≤ C + args.length * smallCost S₀ + 1 ∧
      Bnd S₀ ((Prog.call P args dst).run σ).1 := by
  rw [Prog.run_call']
  exact ⟨by have := tiny_args_cost hS hσ args ha; dsimp only; omega, hσ.update hv dst⟩

theorem call_fst_ne {P : Prog} {args : List Expr} {dst j : ℕ} (h : j ≠ dst) :
    ((Prog.call P args dst).run σ).1 j = σ j := by
  rw [Prog.run_call']; exact Function.update_of_ne h _ _

theorem call_fst_self {P : Prog} {args : List Expr} {dst : ℕ} :
    ((Prog.call P args dst).run σ).1 dst = P.eval (args.map (·.val σ)) := by
  rw [Prog.run_call']; exact Function.update_self _ _ _

theorem set_step (hS : 1 ≤ S₀) (hσ : Bnd S₀ σ) {i : ℕ} {e : Expr} (he : e.Tiny S₀)
    (hv : e.val σ < 2 ^ S₀) :
    ((Prog.set i e).run σ).2 ≤ smallCost S₀ + 1 ∧ Bnd S₀ ((Prog.set i e).run σ).1 :=
  ⟨by rw [Prog.run_set]; have := Expr.tiny_cost hS hσ he; dsimp only; omega, hσ.update hv i⟩

theorem ite_step (hS : 1 ≤ S₀) (hσ : Bnd S₀ σ) {c : Expr} {p r : Prog} {A : ℕ} (hc : c.Tiny S₀)
    (hp : (p.run σ).2 ≤ A ∧ Bnd S₀ (p.run σ).1) (hr : (r.run σ).2 ≤ A ∧ Bnd S₀ (r.run σ).1) :
    ((Prog.ite c p r).run σ).2 ≤ A + smallCost S₀ + 1 ∧ Bnd S₀ ((Prog.ite c p r).run σ).1 := by
  have := Expr.tiny_cost hS hσ hc
  rw [Prog.run_ite]
  by_cases h : c.val σ ≠ 0
  · rw [ite_eq_left h]; exact ⟨by omega, hp.2⟩
  · rw [ite_eq_right h]; exact ⟨by omega, hr.2⟩

theorem seq_step {p r : Prog} {A B : ℕ} (hp : (p.run σ).2 ≤ A ∧ Bnd S₀ (p.run σ).1)
    (hr : ((r.run (p.run σ).1).2 ≤ B ∧ Bnd S₀ (r.run (p.run σ).1).1)) :
    ((Prog.seq p r).run σ).2 ≤ A + B ∧ Bnd S₀ ((Prog.seq p r).run σ).1 := by
  rw [Prog.run_seq]; exact ⟨by dsimp only; omega, hr.2⟩

theorem tiny_reg (j : ℕ) : (Expr.reg j).Tiny S₀ :=
  ⟨by simp [Expr.nodes], by simp only [Expr.maxLit]; exact Nat.two_pow_pos _⟩

theorem tiny_lit {c : ℕ} (h : c < 2 ^ S₀) : (Expr.lit c).Tiny S₀ :=
  ⟨by simp [Expr.nodes], by simp only [Expr.maxLit]; exact h⟩

theorem tiny_cons {e : Expr} {l : List Expr} (he : e.Tiny S₀) (hl : ∀ x ∈ l, x.Tiny S₀) :
    ∀ x ∈ e :: l, x.Tiny S₀ := List.forall_mem_cons.mpr ⟨he, hl⟩

theorem tiny_nil : ∀ x ∈ ([] : List Expr), x.Tiny S₀ := fun _ h ↦ absurd h List.not_mem_nil

theorem two_pow_ge (hS : 3 ≤ S₀) : 8 ≤ 2 ^ S₀ :=
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) hS

/-! **The square root of `-1`** -/

def sqrtCost (S₀ : ℕ) : ℕ := powCost S₀ + 6 * smallCost S₀ + 5

theorem sqrtProg_cost (hS : 3 ≤ S₀) {q : ℕ} (hq : 0 < q) (hq' : q < 2 ^ S₀) :
    sqrtProg.cost [q] ≤ sqrtCost S₀ ∧ sqrtProg.eval [q] < q := by
  have h8 := two_pow_ge hS
  set σ₀ := Store.ofList [q]
  have hb : Bnd S₀ σ₀ := ofList_lt (by simp; omega)
  have h0 : σ₀ 0 = q := rfl
  have hc := call_step (dst := 1) (by omega) hb (P := powModProg)
    (args := [.lit 2, .div (.sub (.reg 0) (.lit 1)) (.lit 4), .reg 0])
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp [Expr.Tiny, Expr.nodes, Expr.maxLit] <;> omega)
    (by simp only [List.map_cons, List.map_nil, Expr.val, h0]
        exact powModProg_cost (by omega) hq (by omega) (by omega) hq')
    (by simp only [List.map_cons, List.map_nil, Expr.val, h0]
        rw [powModProg_eval hq]; exact lt_trans (Nat.mod_lt _ hq) hq')
  have g0 : ((Prog.call powModProg [.lit 2, .div (.sub (.reg 0) (.lit 1)) (.lit 4), .reg 0] 1).run σ₀).1 0 = q := by rw [call_fst_ne (by omega)]; exact h0
  have g1 : ((Prog.call powModProg [.lit 2, .div (.sub (.reg 0) (.lit 1)) (.lit 4), .reg 0] 1).run σ₀).1 1 < q := by
    rw [call_fst_self]; simp only [List.map_cons, List.map_nil, Expr.val, h0]
    rw [powModProg_eval hq]; exact Nat.mod_lt _ hq
  set σ₁ := ((Prog.call powModProg [.lit 2, .div (.sub (.reg 0) (.lit 1)) (.lit 4), .reg 0] 1).run
    σ₀).1
  have hi := ite_step (A := smallCost S₀ + 1) (by omega) hc.2 (c := .lt (.reg 1) (.sub (.reg 0) (.reg 1)))
    (p := .set 0 (.reg 1)) (r := .set 0 (.sub (.reg 0) (.reg 1)))
    (by constructor <;> simp [Expr.nodes, Expr.maxLit])
    (set_step (by omega) hc.2 (by constructor <;> simp [Expr.nodes, Expr.maxLit])
      (by simp only [Expr.val]; omega))
    (set_step (by omega) hc.2 (by constructor <;> simp [Expr.nodes, Expr.maxLit])
      (by simp only [Expr.val]; omega))
  refine ⟨?_, ?_⟩
  · have hs := (seq_step hc hi).1
    simp only [List.length_cons, List.length_nil] at hs
    exact le_trans hs (by unfold sqrtCost; omega)
  · rw [sqrtProg_eval hq]
    unfold sqrtNegOne rootTwo
    have := Nat.mod_lt (2 ^ ((q - 1) / 4)) hq
    omega

/-! **The column map** -/

theorem call_frame {P : Prog} {args : List Expr} {dst a b c : ℕ} (hd : 3 ≤ dst)
    (h : σ 0 = a ∧ σ 1 = b ∧ σ 2 = c) :
    ((Prog.call P args dst).run σ).1 0 = a ∧ ((Prog.call P args dst).run σ).1 1 = b ∧
      ((Prog.call P args dst).run σ).1 2 = c := by
  rw [call_fst_ne (by omega), call_fst_ne (by omega), call_fst_ne (by omega)]; exact h

theorem entry_step (hS : 3 ≤ S₀) (hσ : Bnd S₀ σ) {q i : ℕ} (h0 : σ 0 = q) (h2 : σ 2 = i)
    (hq : 0 < q) (f : ℤ × ℤ × ℤ × ℤ → ℤ) {L : List (ℤ × ℤ × ℤ × ℤ)} (hi : i < L.length)
    (hL : L.length ≤ 2 ^ S₀) (hf : ∀ t ∈ L, (f t).natAbs < 2 ^ S₀) (dst : ℕ) :
    ((Prog.call (entryProg f L) [.reg 0, .reg 2] dst).run σ).2 ≤
        entryCost S₀ L.length + 2 * smallCost S₀ + 1 ∧
      Bnd S₀ ((Prog.call (entryProg f L) [.reg 0, .reg 2] dst).run σ).1 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hm : [Expr.reg 0, Expr.reg 2].map (·.val σ) = [q, i] := by simp [Expr.val, h0, h2]
  have hq' : q < 2 ^ S₀ := by rw [← h0]; exact hσ 0
  have c := call_step (by omega) hσ (P := entryProg f L) (dst := dst)
    (args := [.reg 0, .reg 2]) (tiny_cons (tiny_reg 0) (tiny_cons (tiny_reg 2) tiny_nil))
    (C := entryCost S₀ L.length)
    (by rw [hm]; exact entryProg_cost (by omega) f L hq' (by rw [← h2]; exact hσ 2) hL hf)
    (by rw [hm, entryProg_eval f L hq hi]; exact lt_trans (ZMod.val_lt _) hq')
  simp only [List.length_cons, List.length_nil] at c
  exact ⟨by have := c.1; omega, c.2⟩

/-- The cost of `colProg L` on a list of `n` ports. -/
def colCost (S₀ n : ℕ) : ℕ := sqrtCost S₀ + 4 * entryCost S₀ n + powCost S₀ + 30 * smallCost S₀ + 30

theorem colPre_cost (hS : 3 ≤ S₀) {L : List (ℤ × ℤ × ℤ × ℤ)} {q v i : ℕ} (hq : 0 < q)
    (hq' : q < 2 ^ S₀) (hv : v < 2 ^ S₀) (hi : i < L.length) (hL : L.length ≤ 2 ^ S₀)
    (hf : ∀ t ∈ L, (qa t).natAbs < 2 ^ S₀ ∧ (qb t).natAbs < 2 ^ S₀ ∧ (qc t).natAbs < 2 ^ S₀ ∧
      (qd t).natAbs < 2 ^ S₀) :
    ((colPre L).run (Store.ofList [q, v, i])).2 ≤
        sqrtCost S₀ + 4 * entryCost S₀ L.length + 12 * smallCost S₀ + 8 ∧
      Bnd S₀ ((colPre L).run (Store.ofList [q, v, i])).1 := by
  have h8 := two_pow_ge hS
  set σ₀ := Store.ofList [q, v, i]
  have b0 : Bnd S₀ σ₀ := ofList_lt (by simp; omega)
  have f0 : σ₀ 0 = q ∧ σ₀ 1 = v ∧ σ₀ 2 = i := ⟨rfl, rfl, rfl⟩
  have hs := sqrtProg_cost hS hq hq'
  have c1 := call_step (by omega) b0 (P := sqrtProg) (args := [.reg 0]) (dst := 3)
    (tiny_cons (tiny_reg 0) tiny_nil)
    (by simp only [List.map_cons, List.map_nil, Expr.val, f0.1]; exact hs.1)
    (by simp only [List.map_cons, List.map_nil, Expr.val, f0.1]; omega)
  have f1 := call_frame (P := sqrtProg) (args := [.reg 0]) (le_refl 3) f0
  set σ₁ := ((Prog.call sqrtProg [.reg 0] 3).run σ₀).1
  have c2 := entry_step hS c1.2 f1.1 f1.2.2 hq qa hi hL (fun t ht ↦ (hf t ht).1) 4
  have f2 := call_frame (P := entryProg qa L) (args := [.reg 0, .reg 2]) (dst := 4) (by omega) f1
  set σ₂ := ((Prog.call (entryProg qa L) [.reg 0, .reg 2] 4).run σ₁).1
  have c3 := entry_step hS c2.2 f2.1 f2.2.2 hq qb hi hL (fun t ht ↦ (hf t ht).2.1) 5
  have f3 := call_frame (P := entryProg qb L) (args := [.reg 0, .reg 2]) (dst := 5) (by omega) f2
  set σ₃ := ((Prog.call (entryProg qb L) [.reg 0, .reg 2] 5).run σ₂).1
  have c4 := entry_step hS c3.2 f3.1 f3.2.2 hq qc hi hL (fun t ht ↦ (hf t ht).2.2.1) 6
  have f4 := call_frame (P := entryProg qc L) (args := [.reg 0, .reg 2]) (dst := 6) (by omega) f3
  set σ₄ := ((Prog.call (entryProg qc L) [.reg 0, .reg 2] 6).run σ₃).1
  have c5 := entry_step hS c4.2 f4.1 f4.2.2 hq qd hi hL (fun t ht ↦ (hf t ht).2.2.2) 7
  set σ₅ := ((Prog.call (entryProg qd L) [.reg 0, .reg 2] 7).run σ₄).1
  have b5 := c5.2
  have hset : ∀ (τ : Store) (k : ℕ) (e : Expr), Bnd S₀ τ → e.Tiny S₀ → e.val τ < 2 ^ S₀ →
      ((Prog.set k e).run τ).2 ≤ smallCost S₀ + 1 ∧ Bnd S₀ ((Prog.set k e).run τ).1 :=
    fun τ k e hτ he hv ↦ set_step (by omega) hτ he hv
  have t1 : Expr.Tiny S₀ (.lit 1) := tiny_lit (by omega)
  have t0 : Expr.Tiny S₀ (.lit 0) := tiny_lit (by omega)
  have tr : Expr.Tiny S₀ (.reg 1) := tiny_reg 1
  have c6 := ite_step (by omega) b5 (c := .lt (.reg 1) (.reg 0))
    (⟨by simp [Expr.nodes], by simp [Expr.maxLit]⟩)
    (seq_step (hset _ 8 _ b5 tr (b5 1)) (hset _ 9 _ (hset _ 8 _ b5 tr (b5 1)).2 t1
      (by simp only [Expr.val]; omega)))
    (seq_step (hset _ 8 _ b5 t1 (by simp only [Expr.val]; omega))
      (hset _ 9 _ (hset _ 8 _ b5 t1 (by simp only [Expr.val]; omega)).2 t0 (by simp only [Expr.val]; omega)))
  have h := seq_step c1 (seq_step c2 (seq_step c3 (seq_step c4 (seq_step c5 c6))))
  simp only [List.length_cons, List.length_nil] at h
  exact ⟨le_trans h.1 (by omega), h.2⟩

theorem set_fst_ne {i j : ℕ} {e : Expr} (h : j ≠ i) : ((Prog.set i e).run σ).1 j = σ j := by
  rw [Prog.run_set]; exact Function.update_of_ne h _ _

theorem colPost_cost (hS : 3 ≤ S₀) (hσ : Bnd S₀ σ) {q : ℕ} (h0 : σ 0 = q) (hq : 0 < q) :
    (colPost.run σ).2 ≤ powCost S₀ + 8 * smallCost S₀ + 5 ∧ Bnd S₀ (colPost.run σ).1 := by
  have h8 := two_pow_ge hS
  have hq' : q < 2 ^ S₀ := by rw [← h0]; exact hσ 0
  have tz : ∀ e : Expr, e.nodes ≤ 100 → e.maxLit ≤ 2 → e.Tiny S₀ :=
    fun e hn hl ↦ ⟨hn, by omega⟩
  have d1 := set_step (by omega) hσ (i := 10) (e := row0E)
    (tz _ (by simp [row0E, Expr.nodes]) (by simp [row0E, Expr.maxLit]))
    (by simp only [row0E, Expr.val]; rw [h0]; exact lt_trans (Nat.mod_lt _ hq) hq')
  have g1 : ((Prog.set 10 row0E).run σ).1 0 = q := by rw [set_fst_ne (by omega)]; exact h0
  set σ₁ := ((Prog.set 10 row0E).run σ).1
  have d2 := set_step (by omega) d1.2 (i := 11) (e := row1E)
    (tz _ (by simp [row1E, Expr.nodes]) (by simp [row1E, Expr.maxLit]))
    (by simp only [row1E, Expr.val]; rw [g1]; exact lt_trans (Nat.mod_lt _ hq) hq')
  have g2 : ((Prog.set 11 row1E).run σ₁).1 0 = q := by rw [set_fst_ne (by omega)]; exact g1
  set σ₂ := ((Prog.set 11 row1E).run σ₁).1
  have b2 := d2.2
  have d3 := call_step (by omega) b2 (P := powModProg) (dst := 12)
    (args := [.reg 11, .sub (.reg 0) (.lit 2), .reg 0])
    (tiny_cons (tiny_reg 11) (tiny_cons (tz _ (by simp [Expr.nodes]) (by simp [Expr.maxLit]))
      (tiny_cons (tiny_reg 0) tiny_nil)))
    (by simp only [List.map_cons, List.map_nil, Expr.val, g2]
        exact powModProg_cost (by omega) hq (b2 11) (by omega) hq')
    (by simp only [List.map_cons, List.map_nil, Expr.val, g2]
        rw [powModProg_eval hq]; exact lt_trans (Nat.mod_lt _ hq) hq')
  have g3 : ((Prog.call powModProg [.reg 11, .sub (.reg 0) (.lit 2), .reg 0] 12).run σ₂).1 0 = q := by
    rw [call_fst_ne (by omega)]; exact g2
  set σ₃ := ((Prog.call powModProg [.reg 11, .sub (.reg 0) (.lit 2), .reg 0] 12).run σ₂).1
  have b3 := d3.2
  have d4 := ite_step (by omega) b3 (c := .eq (.reg 11) (.lit 0))
    (tz _ (by simp [Expr.nodes]) (by simp [Expr.maxLit]))
    (set_step (by omega) b3 (i := 0) (tiny_reg 0) (b3 0))
    (set_step (by omega) b3 (i := 0) (e := .mod (.mul (.reg 10) (.reg 12)) (.reg 0))
      (tz _ (by simp [Expr.nodes]) (by simp [Expr.maxLit]))
      (by simp only [Expr.val]; rw [g3]; exact lt_trans (Nat.mod_lt _ hq) hq'))
  have h := seq_step d1 (seq_step d2 (seq_step d3 d4))
  simp only [List.length_cons, List.length_nil] at h
  exact ⟨le_trans h.1 (by omega), h.2⟩

theorem colProg_cost (hS : 3 ≤ S₀) {L : List (ℤ × ℤ × ℤ × ℤ)} {q v i : ℕ} (hq : 0 < q)
    (hq' : q < 2 ^ S₀) (hv : v < 2 ^ S₀) (hi : i < L.length) (hL : L.length ≤ 2 ^ S₀)
    (hf : ∀ t ∈ L, (qa t).natAbs < 2 ^ S₀ ∧ (qb t).natAbs < 2 ^ S₀ ∧ (qc t).natAbs < 2 ^ S₀ ∧
      (qd t).natAbs < 2 ^ S₀) :
    (colProg L).cost [q, v, i] ≤ colCost S₀ L.length := by
  have c := colPre_cost hS hq hq' hv hi hL hf
  have h := seq_step c (colPost_cost hS c.2 (colPre_facts L hq (v := v) hi).1 hq)
  exact le_trans h.1 (by unfold colCost sqrtCost; omega)

end Uniform

end
