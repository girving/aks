module
/-
  # LPS Routing as a Program

  The block halver's round `t` moves the row-`r` wire of each block along `route P t r`
  (`AKS/Halver/BlockNet.lean`), the composition `P 0 r ∘ ⋯ ∘ P (t - 1) r` of LPS edge labels.
  `routeProg p T` computes it for `t ≤ T`, with `p k` the degree of round `k`, and
  `routeInvProg p T` its inverse, by `T` nested calls of `colProg`.
-/
public import AKS.Uniform.LPSPort
public import AKS.Halver.BlockNet

@[expose] public section

namespace Uniform

open LPS

variable {q R : ℕ}

/-- Round `k` reroutes row `r` along edge label `r mod (p k + 1)`, as in `LPS.sepNet`. -/
def lpsPerm (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp4 : ∀ k, p k % 4 = 1) [Fact q.Prime]
    (hpq : ∀ k, p k ≠ q) (k : ℕ) (r : Fin R) : Equiv.Perm (Fin (q + 1)) :=
  portPerm (hp k) (hp4 k) (hpq k) ⟨r.val % (p k + 1), Nat.mod_lt _ (by omega)⟩

/-- `route` by its first round: `route P (t + 1) r = P 0 r * route (P ∘ succ) t r`. -/
theorem route_succ' {N : ℕ} (P : ℕ → Fin R → Equiv.Perm (Fin N)) (t : ℕ) (r : Fin R) :
    route P (t + 1) r = P 0 r * route (fun k ↦ P (k + 1)) t r := by
  induction t with
  | zero => simp [route]
  | succ t ih =>
    change route P (t + 1) r * P (t + 1) r = _
    rw [ih, mul_assoc]; rfl

/-- `route` with rounds of degrees `p 0, …, p (T - 1)`, from inputs `q, v, r, t`. -/
def routeProg (p : ℕ → ℕ) : ℕ → Prog
  | 0 => .set 0 (.reg 1)
  | T + 1 => .ite (.eq (.reg 3) (.lit 0)) (.set 0 (.reg 1))
      (.seq (.call (routeProg (fun k ↦ p (k + 1)) T) [.reg 0, .reg 1, .reg 2, .sub (.reg 3) (.lit 1)] 4)
        (.call (colProg (shellList (p 0))) [.reg 0, .reg 4, .mod (.reg 2) (.lit (p 0 + 1))] 0))

/-- The inverse of `route`, from inputs `q, v, r, t`. -/
def routeInvProg (p : ℕ → ℕ) : ℕ → Prog
  | 0 => .set 0 (.reg 1)
  | T + 1 => .ite (.eq (.reg 3) (.lit 0)) (.set 0 (.reg 1))
      (.seq (.call (colProg ((shellList (p 0)).map conj)) [.reg 0, .reg 1, .mod (.reg 2) (.lit (p 0 + 1))] 4)
        (.call (routeInvProg (fun k ↦ p (k + 1)) T) [.reg 0, .reg 4, .reg 2, .sub (.reg 3) (.lit 1)] 0))

theorem routeProg_eval (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp4 : ∀ k, p k % 4 = 1)
    [Fact q.Prime] (hpq : ∀ k, p k ≠ q) (h5 : q % 8 = 5) (T : ℕ) {t : ℕ} (ht : t ≤ T)
    (r : Fin R) (v : Fin (q + 1)) :
    (routeProg p T).eval [q, v, r, t] = (route (lpsPerm p hp hp4 hpq) t r v).val := by
  induction T generalizing p t v with
  | zero =>
    obtain rfl : t = 0 := by omega
    rfl
  | succ T ih =>
    rcases t with _ | t
    · simp [Prog.eval, routeProg, Prog.run_ite, Expr.val, Store.ofList, route]
    · have e := ih (fun k ↦ p (k + 1)) (fun k ↦ hp (k + 1)) (fun k ↦ hp4 (k + 1))
        (fun k ↦ hpq (k + 1)) (t := t) (by omega) v
      simp only [Prog.eval, routeProg, Prog.run_ite, Prog.run_seq, Prog.run_call', List.map_cons,
        List.map_nil, Expr.val]
      have s0 : Store.ofList [q, v.val, r.val, t + 1] 0 = q := rfl
      have s1 : Store.ofList [q, v.val, r.val, t + 1] 1 = v.val := rfl
      have s2 : Store.ofList [q, v.val, r.val, t + 1] 2 = r.val := rfl
      have s3 : Store.ofList [q, v.val, r.val, t + 1] 3 = t + 1 := rfl
      simp only [s0, s1, s2, s3, Nat.add_one_ne_zero, ↓reduceIte, ne_eq, not_true_eq_false,
        Nat.add_sub_cancel]
      simp only [Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 4 by omega),
        Function.update_of_ne (show (2 : ℕ) ≠ 4 by omega), s0, s2]
      change (colProg (shellList (p 0))).eval
        [q, (routeProg (fun k ↦ p (k + 1)) T).eval [q, v, r, t], r.val % (p 0 + 1)] = _
      rw [e, route_succ', Equiv.Perm.mul_apply]
      exact colProg_portPerm (hp 0) (hp4 0) (hpq 0) h5 _ ⟨r.val % (p 0 + 1), Nat.mod_lt _ (by omega)⟩

theorem routeInvProg_eval (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp4 : ∀ k, p k % 4 = 1)
    [Fact q.Prime] (hpq : ∀ k, p k ≠ q) (h5 : q % 8 = 5) (T : ℕ) {t : ℕ} (ht : t ≤ T)
    (r : Fin R) (v : Fin (q + 1)) :
    (routeInvProg p T).eval [q, v, r, t] = ((route (lpsPerm p hp hp4 hpq) t r).symm v).val := by
  induction T generalizing p t v with
  | zero =>
    obtain rfl : t = 0 := by omega
    rfl
  | succ T ih =>
    rcases t with _ | t
    · simp [Prog.eval, routeInvProg, Prog.run_ite, Expr.val, Store.ofList, route]; rfl
    · simp only [Prog.eval, routeInvProg, Prog.run_ite, Prog.run_seq, Prog.run_call',
        List.map_cons, List.map_nil, Expr.val]
      have s0 : Store.ofList [q, v.val, r.val, t + 1] 0 = q := rfl
      have s1 : Store.ofList [q, v.val, r.val, t + 1] 1 = v.val := rfl
      have s2 : Store.ofList [q, v.val, r.val, t + 1] 2 = r.val := rfl
      have s3 : Store.ofList [q, v.val, r.val, t + 1] 3 = t + 1 := rfl
      simp only [s0, s1, s2, s3, Nat.add_one_ne_zero, ↓reduceIte, ne_eq, not_true_eq_false]
      simp only [Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 4 by omega),
        Function.update_of_ne (show (2 : ℕ) ≠ 4 by omega),
        Function.update_of_ne (show (3 : ℕ) ≠ 4 by omega), s0, s2, s3, Nat.add_sub_cancel]
      set i : Fin (p 0 + 1) := ⟨r.val % (p 0 + 1), Nat.mod_lt _ (by omega)⟩
      have e1 := colProg_portPerm_symm (hp 0) (hp4 0) (hpq 0) h5 v i
      change (routeInvProg (fun k ↦ p (k + 1)) T).eval
        [q, (colProg ((shellList (p 0)).map conj)).eval [q, v, i.val], r, t] = _
      rw [e1, ih (fun k ↦ p (k + 1)) (fun k ↦ hp (k + 1)) (fun k ↦ hp4 (k + 1))
        (fun k ↦ hpq (k + 1)) (t := t) (by omega), route_succ', Equiv.Perm.mul_def,
        Equiv.symm_trans_apply]
      rfl

end Uniform

end
