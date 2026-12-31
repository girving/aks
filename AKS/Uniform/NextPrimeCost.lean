module
/-
  # The Next Prime by Scanning: Cost

  `scanProg_cost`: the scan costs at most `scanC (b + 1)^scanD`, `b` the bit length of `n`.
  Every value it handles is at most `K = n + C b^e + C + 8`, of bit length `S ≤ (2C + 11)(b + 1)^(e + 1)`;
  each of the `C b^e` passes costs one primality test and two small expressions, polynomial in
  `S`. No gap hypothesis is needed for the cost: the scan has a fixed length.

  `PrimalityProg.nextPrimeProg`: a primality test and `SmallGaps C e` give a `NextPrimeProg`.
-/

public import AKS.Uniform.NextPrimeScan
public import AKS.Uniform.ExprBound
public import AKS.Uniform.Size

@[expose] public section

namespace Uniform

theorem Expr.cost_le_cube {s : Store} {S : ℕ} (hS : 1 ≤ S) (hs : ∀ i, s i < 2 ^ S) (e : Expr)
    (hl : e.maxLit < 2 ^ S) : e.cost s ≤ e.nodes ^ 3 * (S + 1) ^ 2 := by
  have h := Expr.cost_le_uniform hS hs e hl
  have h1 : S * e.nodes + 1 ≤ e.nodes * (S + 1) := by have := Expr.nodes_pos e; nlinarith
  calc e.cost s ≤ e.nodes * (S * e.nodes + 1) ^ 2 := h
    _ ≤ e.nodes * (e.nodes * (S + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
    _ = e.nodes ^ 3 * (S + 1) ^ 2 := by ring

theorem powExpr_nodes : ∀ k, (powExpr k).nodes = 3 * k + 1
  | 0 => rfl
  | k + 1 => by simp only [powExpr, Expr.nodes, powExpr_nodes k]; ring

theorem powExpr_maxLit : ∀ k, (powExpr k).maxLit = 1
  | 0 => rfl
  | k + 1 => by simp only [powExpr, Expr.maxLit, powExpr_maxLit k]; rfl

theorem scanStep_one (s : Store) : scanStep s 1 = s 1 + 1 := by
  unfold scanStep; split <;> simp [scanMid]

theorem scanStep_le (s : Store) (hs : ∀ i, s i ≤ s 1 + 1) (i : ℕ) : scanStep s i ≤ s 1 + 2 := by
  have := hs i; have := hs 2
  by_cases h1 : i = 1
  · subst h1; rw [scanStep_one]; omega
  by_cases h2 : i = 2
  · subst h2; unfold scanStep; split
    · simp
    · simp [scanMid]; omega
  by_cases h3 : i = 3
  · subst h3; unfold scanStep; split <;> simp [scanMid] <;> split_ifs <;> omega
  · unfold scanStep; split <;> simp [scanMid, h1, h2, h3] <;> omega

theorem scanStep_iter_le (s : Store) (hs : ∀ i, s i ≤ s 1 + 1) : ∀ j,
    (scanStep^[j] s) 1 = s 1 + j ∧ ∀ i, (scanStep^[j] s) i ≤ s 1 + j + 1
  | 0 => ⟨rfl, hs⟩
  | j + 1 => by
    obtain ⟨h1, h⟩ := scanStep_iter_le s hs j
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [scanStep_one, h1]; omega, fun i ↦ ?_⟩
    have := scanStep_le (scanStep^[j] s) (fun i ↦ by rw [h1]; exact h i) i
    rw [h1] at this
    omega

/-- One pass costs a primality test and two small expressions. -/
theorem scanBody_cost (T : PrimalityProg) (r : Store) {S : ℕ} (hS : 1 ≤ S)
    (hr : ∀ i, r i < 2 ^ S) (h1 : r 1 + 1 < 2 ^ S) (h8 : 8 < 2 ^ S) :
    ((scanBody T.prog).run r).2 ≤ (T.c + 1365) * (S + 1) ^ (T.d + 2) := by
  have hσ1 := update_lt hr h1 1
  have hev : T.prog.eval [r 1 + 1] < 2 ^ S := by rw [T.eval_eq]; split <;> omega
  have hσ2 := update_lt hσ1 hev 3
  have c1 := Expr.cost_le_cube hS hr (.add (.reg 1) (.lit 1)) (by simp [Expr.maxLit]; omega)
  have c2 := Expr.cost_le_cube hS hσ2 foundExpr (by simp [foundExpr, Expr.maxLit]; omega)
  have c3 := T.cost_le (r 1 + 1)
  have hsz : (r 1 + 1).size ≤ S := Nat.size_le.mpr h1
  have hX : (S + 1) ^ 2 ≤ (S + 1) ^ (T.d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hY : T.c * ((r 1 + 1).size + 1) ^ T.d ≤ T.c * (S + 1) ^ (T.d + 2) :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have h1X := Nat.one_le_pow (T.d + 2) (S + 1) (by omega)
  simp only [scanBody, Prog.run_seq, Prog.run_set, Prog.run_ite, Prog.run_call', List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Expr.val, Function.update_self]
  rw [show foundExpr.nodes = 11 from rfl] at c2
  rw [show (Expr.add (.reg 1) (.lit 1)).nodes = 3 from rfl] at c1
  simp only [Nat.reducePow] at c1 c2
  have hreg : ∀ σ : Store, (Expr.reg 1).cost σ = 1 := fun _ ↦ rfl
  rw [Nat.add_mul, hreg]
  split <;> simp only [hreg, Prog.run] <;> omega

/-- The constant of the scan's cost bound. -/
def scanC (T : PrimalityProg) (C e : ℕ) : ℕ :=
  C * (T.c + 1366) * (2 * C + 11) ^ (T.d + 2) + (3 * e + 3) ^ 3 * (2 * C + 11) ^ 2 + 5

/-- The exponent of the scan's cost bound. -/
def scanD (T : PrimalityProg) (e : ℕ) : ℕ := e + (e + 1) * (T.d + 2)

/-- The bit length of the largest value bounds by a polynomial in `b + 1`. -/
theorem scan_size_le (C e n : ℕ) :
    (n + (C * n.size ^ e + C + 8)).size + 1 ≤ (2 * C + 11) * (n.size + 1) ^ (e + 1) := by
  have h1 := size_add_le n (C * n.size ^ e + C + 8)
  have h2 := Expr.size_le_self (C * n.size ^ e + C + 8)
  have hP1 : n.size + 1 ≤ (n.size + 1) ^ (e + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n.size + 1) (by omega : 1 ≤ e + 1)
  have hP2 : n.size ^ e ≤ (n.size + 1) ^ (e + 1) :=
    (Nat.pow_le_pow_left (by omega) e).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hP3 : C * n.size ^ e ≤ C * (n.size + 1) ^ (e + 1) := Nat.mul_le_mul_left _ hP2
  have hP4 : C ≤ C * (n.size + 1) ^ (e + 1) :=
    Nat.le_mul_of_pos_right C (Nat.one_le_pow _ _ (by omega))
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem scanProg_cost (T : PrimalityProg) (C e n : ℕ) :
    (scanProg T.prog C e).cost [n] ≤ scanC T C e * (n.size + 1) ^ scanD T e := by
  set G := C * n.size ^ e with hG
  set K := n + (G + C + 8) with hK
  set S := K.size with hSdef
  have hKS : K < 2 ^ S := Nat.lt_size_self K
  have hS : 1 ≤ S := Nat.size_pos.mpr (by omega)
  have h8 : 8 < 2 ^ S := by omega
  -- The loop, from any store holding `n, n, 0, 0, …`.
  have key : ∀ s : Store, s 0 = n → s 1 = n → (∀ i, s i ≤ n) →
      (Prog.iter (scanBody T.prog).run ((gapExpr C e).val s) s).2 ≤
        G * ((T.c + 1365) * (S + 1) ^ (T.d + 2) + 1) := by
    intro s h0 h1 hs
    rw [gapExpr_val, h0]
    apply Prog.iter_cost_le_of _ scanStep (scanStep_body _ T.eval_eq)
    intro j hj
    obtain ⟨i1, hle⟩ := scanStep_iter_le s (fun i ↦ by have := hs i; omega) j
    apply scanBody_cost T _ hS (fun i ↦ by have := hle i; omega) (by omega) h8
  have hgap : ∀ s : Store, (∀ i, s i ≤ n) →
      (gapExpr C e).cost s ≤ (3 * e + 3) ^ 3 * (S + 1) ^ 2 := by
    intro s hs
    have := Expr.cost_le_cube (s := s) hS (fun i ↦ by have := hs i; omega) (gapExpr C e)
      (by simp only [gapExpr, Expr.maxLit, powExpr_maxLit]; omega)
    simpa only [gapExpr, Expr.nodes, powExpr_nodes, show 1 + (3 * e + 1) + 1 = 3 * e + 3 by ring]
      using this
  have hs1 : ∀ i, Function.update (Store.ofList [n]) 1 n i ≤ n := by
    intro i; by_cases h : i = 1
    · simp [h]
    · simp only [Function.update_of_ne h, Store.ofList]
      rcases i with _ | i
      · simp
      · simp
  have k1 := key (Function.update (Store.ofList [n]) 1 n) (by simp [Store.ofList]) (by simp) hs1
  have k2 := hgap _ hs1
  simp only [Prog.cost, scanProg, Prog.run_seq, Prog.run_set, Prog.run_loop, Expr.cost]
  rw [show Expr.val (Store.ofList [n]) (.reg 0) = n by simp [Expr.val, Store.ofList]]
  -- Polynomial bounds in `B = b + 1`.
  set B := n.size + 1 with hB
  set A := 2 * C + 11 with hA
  set D := T.d + 2 with hD
  have hSA : S + 1 ≤ A * B ^ (e + 1) := scan_size_le C e n
  have hB1 : 1 ≤ B := by omega
  have hGB : G ≤ C * B ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)
  have hSD : (S + 1) ^ D ≤ A ^ D * B ^ ((e + 1) * D) := by
    calc (S + 1) ^ D ≤ (A * B ^ (e + 1)) ^ D := Nat.pow_le_pow_left hSA D
      _ = A ^ D * B ^ ((e + 1) * D) := by rw [Nat.mul_pow, ← pow_mul]
  have hS2 : (S + 1) ^ 2 ≤ A ^ 2 * B ^ scanD T e := by
    calc (S + 1) ^ 2 ≤ (A * B ^ (e + 1)) ^ 2 := Nat.pow_le_pow_left hSA 2
      _ = A ^ 2 * B ^ ((e + 1) * 2) := by rw [Nat.mul_pow, ← pow_mul]
      _ ≤ A ^ 2 * B ^ scanD T e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1
          (by simp only [scanD]; nlinarith))
  have hloop : G * ((T.c + 1365) * (S + 1) ^ D + 1) ≤
      C * (T.c + 1366) * A ^ D * B ^ scanD T e := by
    have h1 : 1 ≤ (S + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    calc G * ((T.c + 1365) * (S + 1) ^ D + 1) ≤ C * B ^ e * ((T.c + 1366) * (A ^ D * B ^ ((e + 1) * D))) :=
          Nat.mul_le_mul hGB (by nlinarith)
      _ = C * (T.c + 1366) * A ^ D * B ^ scanD T e := by
          simp only [scanD, hD, pow_add]; ring
  have hfive : 5 ≤ 5 * B ^ scanD T e := by
    have := Nat.one_le_pow (scanD T e) B hB1; omega
  have hgapB : (3 * e + 3) ^ 3 * (S + 1) ^ 2 ≤ (3 * e + 3) ^ 3 * A ^ 2 * B ^ scanD T e := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hS2
  have hC : scanC T C e * B ^ scanD T e = C * (T.c + 1366) * A ^ D * B ^ scanD T e +
      (3 * e + 3) ^ 3 * A ^ 2 * B ^ scanD T e + 5 * B ^ scanD T e := by
    simp only [scanC, hA, hD]; ring
  rw [hC]
  have k2' : (gapExpr C e).cost (Function.update (Store.ofList [n]) 1 n) ≤
      (3 * e + 3) ^ 3 * A ^ 2 * B ^ scanD T e := k2.trans hgapB
  have k1' := k1.trans hloop
  omega

/-- The next-prime program from a primality test and a gap bound: scan `C b^e` candidates. -/
def PrimalityProg.nextPrimeProg (T : PrimalityProg) {C e : ℕ} (hg : SmallGaps C e) :
    NextPrimeProg where
  prog := scanProg T.prog C e
  c := scanC T C e
  d := scanD T e
  eval_eq n hn h := (scanProg_isNextPrime T.prog T.eval_eq C e n (hg n hn)).eq_find h
  cost_le n := scanProg_cost T C e n

end Uniform

end
