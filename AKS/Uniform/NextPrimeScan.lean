module
/-
  # The Next Prime by Scanning

  `scanProg T C e`: on input `[n]`, try `m = n + 1, …, n + C b^e` (`b` the bit length of `n`),
  calling the primality test `T` on each, and keep the first prime `≡ 5 (mod 8)`. Loops have no
  early exit, so the scan runs to the end and stops recording once register `2` is set.
  `scanProg_isNextPrime`: when such a prime lies within the scanned range, the output is the
  least prime `≡ 5 (mod 8)` above `n`.

  Registers: `0 = n`, `1 = m`, `2 =` the prime found (`0` before), `3 = [m prime]`.
-/

public import AKS.Uniform.NextPrime
public import AKS.Uniform.Lib

@[expose] public section

namespace Uniform

/-- `(size (reg 0))^k`. -/
def powExpr : ℕ → Expr
  | 0 => .lit 1
  | k + 1 => .mul (powExpr k) (.size (.reg 0))

/-- The scan length `C b^e`, `b` the bit length of register `0`. -/
def gapExpr (C e : ℕ) : Expr := .mul (.lit C) (powExpr e)

theorem powExpr_val (s : Store) : ∀ k, (powExpr k).val s = (s 0).size ^ k
  | 0 => rfl
  | k + 1 => by simp only [powExpr, Expr.val, powExpr_val s k, pow_succ]

theorem gapExpr_val (s : Store) (C e : ℕ) : (gapExpr C e).val s = C * (s 0).size ^ e := by
  simp only [gapExpr, Expr.val, powExpr_val]

/-- `[nothing found yet] · [m prime] · [m % 8 = 5]`. -/
def foundExpr : Expr :=
  .mul (.eq (.reg 2) (.lit 0)) (.mul (.reg 3) (.eq (.mod (.reg 1) (.lit 8)) (.lit 5)))

/-- One candidate: step `m`, test it, record it if it is the first prime `≡ 5 (mod 8)`. -/
def scanBody (T : Prog) : Prog :=
  .seq (.set 1 (.add (.reg 1) (.lit 1)))
    (.seq (.call T [.reg 1] 3) (.ite foundExpr (.set 2 (.reg 1)) .skip))

/-- The scan from `n + 1`, of length `C b^e`. -/
def scanProg (T : Prog) (C e : ℕ) : Prog :=
  .seq (.set 1 (.reg 0)) (.seq (.loop (gapExpr C e) (scanBody T)) (.set 0 (.reg 2)))

/-- The store after stepping and testing `m`. -/
def scanMid (s : Store) : Store :=
  Function.update (Function.update s 1 (s 1 + 1)) 3 (if (s 1 + 1).Prime then 1 else 0)

/-- The effect of `scanBody`. -/
def scanStep (s : Store) : Store :=
  if s 2 = 0 ∧ (s 1 + 1).Prime ∧ (s 1 + 1) % 8 = 5 then Function.update (scanMid s) 2 (s 1 + 1)
  else scanMid s

theorem foundExpr_val (s : Store) :
    (foundExpr.val (scanMid s) ≠ 0) ↔ (s 2 = 0 ∧ (s 1 + 1).Prime ∧ (s 1 + 1) % 8 = 5) := by
  simp only [foundExpr, Expr.val, scanMid, Function.update_self,
    Function.update_of_ne (show (2 : ℕ) ≠ 3 by decide), Function.update_of_ne (show (2 : ℕ) ≠ 1 by decide),
    Function.update_of_ne (show (1 : ℕ) ≠ 3 by decide)]
  by_cases a : s 2 = 0 <;> by_cases b : (s 1 + 1).Prime <;> by_cases c : (s 1 + 1) % 8 = 5 <;>
    simp [a, b, c]

theorem scanStep_body (T : Prog) (hT : ∀ m, T.eval [m] = if m.Prime then 1 else 0) (s : Store) :
    ((scanBody T).run s).1 = scanStep s := by
  have hcall : ((Prog.call T [.reg 1] 3).run (Function.update s 1 (s 1 + 1))).1 = scanMid s := by
    simp [Prog.run_call', Expr.val, hT, scanMid]
  simp only [scanBody, Prog.run_seq, Prog.run_set, Prog.run_ite]
  rw [show Expr.val s (.add (.reg 1) (.lit 1)) = s 1 + 1 from rfl, hcall, scanStep]
  by_cases hg : s 2 = 0 ∧ (s 1 + 1).Prime ∧ (s 1 + 1) % 8 = 5
  · have hv := (foundExpr_val s).mpr hg
    simp only [hv, hg, ne_eq, not_false_eq_true, ↓reduceIte, and_self]
    show Function.update (scanMid s) 2 ((scanMid s) 1) = _
    rw [show (scanMid s) 1 = s 1 + 1 by simp [scanMid]]
  · have hv : ¬foundExpr.val (scanMid s) ≠ 0 := fun h ↦ hg ((foundExpr_val s).mp h)
    simp only [hv, hg, ↓reduceIte]
    rfl

/-- After `j` steps from `m = n` with nothing found: either nothing in `(n, n + j]`, or register
    `2` holds the least prime `≡ 5 (mod 8)` above `n`, within `n + j`. -/
theorem scanStep_iter (s : Store) (h2 : s 2 = 0) : ∀ j,
    (scanStep^[j] s) 0 = s 0 ∧ (scanStep^[j] s) 1 = s 1 + j ∧
      (((scanStep^[j] s) 2 = 0 ∧ ∀ m, s 1 < m → m ≤ s 1 + j → ¬(m.Prime ∧ m % 8 = 5)) ∨
        (IsNextPrime (s 1) ((scanStep^[j] s) 2) ∧ (scanStep^[j] s) 2 ≤ s 1 + j))
  | 0 => ⟨rfl, rfl, Or.inl ⟨h2, fun m h1 h2 ↦ absurd h2 (by omega)⟩⟩
  | j + 1 => by
    obtain ⟨i0, i1, i2⟩ := scanStep_iter s h2 j
    rw [Function.iterate_succ_apply']
    set r := scanStep^[j] s
    have m0 : (scanMid r) 0 = r 0 := by simp [scanMid]
    have m1 : (scanMid r) 1 = r 1 + 1 := by simp [scanMid]
    have m2 : (scanMid r) 2 = r 2 := by simp [scanMid]
    by_cases hg : r 2 = 0 ∧ (r 1 + 1).Prime ∧ (r 1 + 1) % 8 = 5
    · simp only [scanStep, hg, and_self, ↓reduceIte]
      refine ⟨by simp [m0, i0], by simp [m1, i1]; omega, Or.inr ⟨?_, by simp [i1]; omega⟩⟩
      simp only [Function.update_self]
      rcases i2 with ⟨-, hnone⟩ | ⟨hq, -⟩
      · rw [i1] at hg ⊢
        exact ⟨hg.2.1, hg.2.2, by omega, fun m h1 h2 ↦ hnone m h1 (by omega)⟩
      · exact absurd hg.1 (by have := hq.2.2.1; omega)
    · rw [i1] at hg
      simp only [scanStep, i1, hg, ↓reduceIte, m0, m1, m2, i0]
      refine ⟨trivial, by omega, ?_⟩
      rcases i2 with ⟨hz, hnone⟩ | ⟨hq, hle⟩
      · refine Or.inl ⟨hz, fun m h1 h2 hm ↦ ?_⟩
        rcases Nat.lt_or_ge m (s 1 + j + 1) with h | h
        · exact hnone m h1 (by omega) hm
        · rw [show s 1 + j + 1 = m by omega] at hg
          exact hg ⟨hz, hm⟩
      · exact Or.inr ⟨hq, by omega⟩

/-- The scan finds the least prime `≡ 5 (mod 8)` above `n` if one lies within `n + C b^e`. -/
theorem scanProg_isNextPrime (T : Prog) (hT : ∀ m, T.eval [m] = if m.Prime then 1 else 0)
    (C e n : ℕ) (h : ∃ p, p.Prime ∧ p % 8 = 5 ∧ n < p ∧ p ≤ n + C * n.size ^ e) :
    IsNextPrime n ((scanProg T C e).eval [n]) := by
  simp only [Prog.eval, scanProg, Prog.run_seq, Prog.run_set, Prog.run_loop,
    Prog.iter_fst _ scanStep (scanStep_body T hT), Function.update_self, Expr.val, gapExpr_val]
  have key : ∀ s : Store, s 0 = n → s 1 = n → s 2 = 0 →
      IsNextPrime n ((scanStep^[C * (s 0).size ^ e] s) 2) := by
    intro s h0 h1 h2
    obtain ⟨-, -, hs⟩ := scanStep_iter s h2 (C * (s 0).size ^ e)
    rw [h1] at hs
    rcases hs with ⟨-, hnone⟩ | ⟨hq, -⟩
    · obtain ⟨p, hp, h8, hnp, hpG⟩ := h
      exact absurd ⟨hp, h8⟩ (hnone p hnp (by rw [h0]; exact hpG))
    · exact hq
  exact key _ (by simp [Store.ofList]) (by simp [Store.ofList]) (by simp [Store.ofList])

end Uniform

end
