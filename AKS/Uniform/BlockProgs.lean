module
/-
  # Programs for the Blocks of an LPS Block Round

  The helper programs of a union over `blockParts q R U` with `U = route (lpsPerm p …) s`, on
  the union's parameters `[q, R]`: `blockPartP` (block of a wire, plus one), `blockPosP`
  (position in its block: the row), `blockEmbP` (wire of a block's row) and `selProg` (a fixed
  list whose entries are literals or `R`, such as the inner family's parameters).
-/

public import AKS.Uniform.BlockParts
public import AKS.Uniform.LPSRouteCost

@[expose] public section

namespace Uniform

/-- `x mod (q + 1)`, with `q` in register `0`. -/
def colE (x : ℕ) : Expr := .mod (.reg x) (.add (.reg 0) (.lit 1))

/-- `x / (q + 1)`, with `q` in register `0`. -/
def rowE (x : ℕ) : Expr := .div (.reg x) (.add (.reg 0) (.lit 1))

/-- The block of wire `w` plus one, from inputs `q, R, w`. -/
def blockPartP (p : ℕ → ℕ) (s : ℕ) : Prog :=
  .seq (.call (routeInvProg p s) [.reg 0, colE 2, rowE 2, .lit s] 3)
    (.set 0 (.add (.reg 3) (.lit 1)))

/-- The row of wire `w`, from inputs `q, R, w`. -/
def blockPosP : Prog := .set 0 (rowE 2)

/-- The wire of row `a` of block `j`, from inputs `q, R, j, a`. -/
def blockEmbP (p : ℕ → ℕ) (s : ℕ) : Prog :=
  .seq (.call (routeProg p s) [.reg 0, colE 2, .reg 3, .lit s] 4)
    (.set 0 (.add (.reg 4) (.mul (.add (.reg 0) (.lit 1)) (.reg 3))))

/-- An entry of a fixed list: a literal, or `R` for `none`. -/
def selV (R : ℕ) : Option ℕ → ℕ
  | none => R
  | some c => c

/-- `selV` as an expression, with `R` in register `1`. -/
def selE : Option ℕ → Expr
  | none => .reg 1
  | some c => .lit c

/-- Entry `r` of `es.map (selV R)`, from inputs `q, R, j, r`. -/
def selProg : List (Option ℕ) → Prog
  | [] => .set 0 (.lit 0)
  | e :: es => .ite (.eq (.reg 3) (.lit 0)) (.set 0 (selE e))
      (.seq (.set 3 (.sub (.reg 3) (.lit 1))) (selProg es))

theorem selE_val (σ : Store) : ∀ e, (selE e).val σ = selV (σ 1) e
  | none => rfl
  | some _ => rfl

theorem selProg_run : ∀ (es : List (Option ℕ)) (σ : Store), σ 3 < es.length →
    ((selProg es).run σ).1 0 = (es.map (selV (σ 1))).getD (σ 3) 0
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | e :: es, σ, h => by
    rw [selProg, Prog.run_ite]
    rcases hσ : σ 3 with _ | k
    · simp only [Expr.val, hσ, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, Prog.run_set,
        Function.update_self, selE_val, List.map_cons, List.getD_cons_zero]
    · have e3 : Function.update σ 3 (σ 3 - 1) 3 = k := by rw [Function.update_self, hσ]; rfl
      have e1 : Function.update σ 3 (σ 3 - 1) 1 = σ 1 := Function.update_of_ne (by omega) _ _
      simp only [Expr.val, hσ, Nat.add_one_ne_zero, ↓reduceIte, ne_eq, not_true_eq_false,
        Prog.run_seq, Prog.run_set, List.map_cons, List.getD_cons_succ]
      rw [← hσ, selProg_run es _ (by rw [e3]; simp only [List.length_cons, hσ] at h; omega), e3,
        e1]

theorem selProg_eval (es : List (Option ℕ)) (q R j r : ℕ) (hr : r < es.length) :
    (selProg es).eval ([q, R] ++ [j, r]) = (es.map (selV R)).getD r 0 :=
  selProg_run es _ hr

theorem blockPartP_eval' (p : ℕ → ℕ) (s q R w : ℕ) :
    (blockPartP p s).eval ([q, R] ++ [w]) =
      (routeInvProg p s).eval [q, w % (q + 1), w / (q + 1), s] + 1 := rfl

theorem blockEmbP_eval' (p : ℕ → ℕ) (s q R j a : ℕ) :
    (blockEmbP p s).eval ([q, R] ++ [j, a]) =
      (routeProg p s).eval [q, j % (q + 1), a, s] + (q + 1) * a := rfl

variable {q R : ℕ}

theorem blockPartP_eval (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp4 : ∀ k, p k % 4 = 1)
    [Fact q.Prime] (hpq : ∀ k, p k ≠ q) (h5 : q % 8 = 5) (s : ℕ) (w : Fin (R * (q + 1))) :
    (blockPartP p s).eval ([q, R] ++ [w.val]) =
      match (blockParts q R (route (lpsPerm p hp hp4 hpq) s)).locate w with
      | none => 0
      | some x => x.1 + 1 := by
  rw [blockParts_locate, blockPartP_eval']
  exact congrArg (· + 1) (routeInvProg_eval p hp hp4 hpq h5 s le_rfl w.divNat w.modNat)

theorem blockPosP_eval (U : Fin R → Equiv.Perm (Fin (q + 1))) (w : Fin (R * (q + 1)))
    (x : Σ _ : ℕ, Fin R) (h : (blockParts q R U).locate w = some x) :
    blockPosP.eval ([q, R] ++ [w.val]) = x.2.val := by
  rw [blockParts_locate] at h
  obtain rfl := Option.some.inj h
  rfl

theorem blockEmbP_eval (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp4 : ∀ k, p k % 4 = 1)
    [Fact q.Prime] (hpq : ∀ k, p k ≠ q) (h5 : q % 8 = 5) (s j : ℕ) (a : Fin R) :
    (blockEmbP p s).eval ([q, R] ++ [j, a.val]) =
      ((blockParts q R (route (lpsPerm p hp hp4 hpq) s)).emb j a).val := by
  rw [blockParts_emb_val, blockEmbP_eval']
  exact congrArg (· + (q + 1) * a.val) (routeProg_eval p hp hp4 hpq h5 s le_rfl a (blockCol q j))

end Uniform

end
