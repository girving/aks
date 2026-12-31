module
/-
  # Fitting the Block Separator: Programs

  The fitted LPS block network on `2 m` wires (`AKS/Separator/BlockFit.lean`) has three numbers:
  the prime `q = fitQ m`, the rows `R = fitR m = (2m + q) / (q + 1)` and the offset
  `lo = fitLo m = (R (q + 1) - 2m) / 2`. `fitCore T H` computes them on input `[m]`, with `T`
  a next-prime program (`NextPrimeProg`): registers `1 = q`, `2 = R`, `3 = lo`. `fitQProg`,
  `fitRProg`, `fitLoProg` copy one of them to register `0`.

  `T` is only correct from `X₀ H` on; below it its output may be anything. The core clamps it:
  `q` is set to `0` unless `q < 2 m`, which always holds above the threshold, so the values
  stay of `O(log m)` bits and the cost is bounded at every `m` (`SepFitCost.lean`).

  `sepSelProg C` on `[m, a, b]`: `1` if `SepCfg.net γₑ m` is the fitted network, for
  `γₑ = a / b`, and `0` if it is a bitonic sort (`sepSelProg_eval`, `net_of_sel`).

  Key results:
  - `fitQProg_eval`, `fitRProg_eval`, `fitLoProg_eval`
  - `fitQ_lt`, `fitR_le_two_mul`, `fitLo_le`, and their bit lengths `size_fitQ_le` etc.
  - `sepSelProg_eval`, `net_of_sel`, `sepSelProg_eval_eff`

  Selector inputs: `[m, a, b]` with `γₑ = a / b` (`b > 0` is needed only when `X₀ H ≤ m`).
  For the bag tree, `γₑ = effectiveGamma γ cap (2m)`: with `γ · cap = a / d` as integers, pass
  `[m, a, d · 2m]` (`sepSelProg_eval_eff`).
-/

public import AKS.Uniform.NextPrime
public import AKS.Bags.Params

@[expose] public section

namespace Uniform

open LPS LPS.SepCfg

/-! **Programs** -/

/-- `2 m` for `m` in register `0`. -/
def twoM : Expr := .add (.reg 0) (.reg 0)

/-- `T` on `m / H` into register `1`. -/
def fitCall (T : Prog) (H : ℕ) : Prog := .call T [.div (.reg 0) (.lit H)] 1

/-- Register `1` is cleared unless below `2 m`. -/
def fitClamp : Prog := .ite (.lt (.reg 1) twoM) .skip (.set 1 (.lit 0))

/-- `R = (2m + q) / (q + 1)` into register `2`. -/
def fitRows : Prog := .set 2 (.div (.add twoM (.reg 1)) (.add (.reg 1) (.lit 1)))

/-- `lo = (R (q + 1) - 2m) / 2` into register `3`. -/
def fitOff : Prog := .set 3 (.div (.sub (.mul (.reg 2) (.add (.reg 1) (.lit 1))) twoM) (.lit 2))

/-- `q`, `R`, `lo` into registers `1, 2, 3` from `m` in register `0`. -/
def fitCore (T : Prog) (H : ℕ) : Prog := .seq (fitCall T H) (.seq fitClamp (.seq fitRows fitOff))

/-- The prime `q` on input `[m]`. -/
def fitQProg (T : Prog) (H : ℕ) : Prog := .seq (fitCore T H) (.set 0 (.reg 1))

/-- The rows `R` on input `[m]`. -/
def fitRProg (T : Prog) (H : ℕ) : Prog := .seq (fitCore T H) (.set 0 (.reg 2))

/-- The offset `lo` on input `[m]`. -/
def fitLoProg (T : Prog) (H : ℕ) : Prog := .seq (fitCore T H) (.set 0 (.reg 3))

/-- The clamped prime: `T`'s output if below `2 m`, else `0`. -/
def clampQ (T : Prog) (H m : ℕ) : ℕ := if T.eval [m / H] < m + m then T.eval [m / H] else 0

/-- The rows for a prime `q`. -/
def rowsOf (m q : ℕ) : ℕ := (m + m + q) / (q + 1)

/-- The offset for a prime `q` and rows `R`. -/
def loOf (m q R : ℕ) : ℕ := (R * (q + 1) - (m + m)) / 2

/-- The store after `fitCall`. -/
def fitσ₁ (T : Prog) (H m : ℕ) : Store := Function.update (Store.ofList [m]) 1 (T.eval [m / H])

/-- The store after `fitClamp`. -/
def fitσ₂ (T : Prog) (H m : ℕ) : Store := Function.update (Store.ofList [m]) 1 (clampQ T H m)

/-- The store after `fitRows`. -/
def fitσ₃ (T : Prog) (H m : ℕ) : Store :=
  Function.update (fitσ₂ T H m) 2 (rowsOf m (clampQ T H m))

/-- The store after `fitCore`. -/
def fitStore (T : Prog) (H m : ℕ) : Store :=
  Function.update (fitσ₃ T H m) 3 (loOf m (clampQ T H m) (rowsOf m (clampQ T H m)))

theorem fitσ₁_0 (T : Prog) (H m : ℕ) : fitσ₁ T H m 0 = m := by simp [fitσ₁, Store.ofList]

theorem fitσ₁_1 (T : Prog) (H m : ℕ) : fitσ₁ T H m 1 = T.eval [m / H] := by simp [fitσ₁]

theorem fitσ₂_0 (T : Prog) (H m : ℕ) : fitσ₂ T H m 0 = m := by simp [fitσ₂, Store.ofList]

theorem fitσ₂_1 (T : Prog) (H m : ℕ) : fitσ₂ T H m 1 = clampQ T H m := by simp [fitσ₂]

theorem fitCall_run (T : Prog) (H m : ℕ) :
    ((fitCall T H).run (Store.ofList [m])).1 = fitσ₁ T H m := by
  rw [fitCall, Prog.run_call']; rfl

theorem fitClamp_run (T : Prog) (H m : ℕ) : (fitClamp.run (fitσ₁ T H m)).1 = fitσ₂ T H m := by
  rw [fitClamp, Prog.run_ite]
  have v0 := fitσ₁_0 T H m
  have v1 := fitσ₁_1 T H m
  by_cases h : T.eval [m / H] < m + m
  · have hc : (Expr.lt (.reg 1) twoM).val (fitσ₁ T H m) ≠ 0 := by
      simp only [twoM, Expr.val, v0, v1, h, ↓reduceIte]; decide
    simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte, Prog.run, fitσ₂, clampQ, h]
    rfl
  · have hc : ¬(Expr.lt (.reg 1) twoM).val (fitσ₁ T H m) ≠ 0 := by
      simp only [twoM, Expr.val, v0, v1, h, ↓reduceIte]; decide
    simp only [hc, ↓reduceIte, Prog.run_set, fitσ₂, clampQ, h]
    rw [fitσ₁, Function.update_idem]; rfl

theorem fitRows_run (T : Prog) (H m : ℕ) : (fitRows.run (fitσ₂ T H m)).1 = fitσ₃ T H m := by
  simp only [fitRows, Prog.run_set, fitσ₃, twoM, Expr.val, fitσ₂_0, fitσ₂_1, rowsOf]

theorem fitOff_run (T : Prog) (H m : ℕ) : (fitOff.run (fitσ₃ T H m)).1 = fitStore T H m := by
  have h0 : fitσ₃ T H m 0 = m := by simp [fitσ₃, fitσ₂, Store.ofList]
  have h1 : fitσ₃ T H m 1 = clampQ T H m := by simp [fitσ₃, fitσ₂]
  have h2 : fitσ₃ T H m 2 = rowsOf m (clampQ T H m) := by simp [fitσ₃]
  simp only [fitOff, Prog.run_set, fitStore, twoM, Expr.val, h0, h1, h2, loOf]

theorem fitCore_run (T : Prog) (H m : ℕ) :
    ((fitCore T H).run (Store.ofList [m])).1 = fitStore T H m := by
  simp only [fitCore, Prog.run_seq, fitCall_run, fitClamp_run, fitRows_run, fitOff_run]

theorem fitStore_1 (T : Prog) (H m : ℕ) : fitStore T H m 1 = clampQ T H m := by
  simp [fitStore, fitσ₃, fitσ₂]

theorem fitStore_2 (T : Prog) (H m : ℕ) : fitStore T H m 2 = rowsOf m (clampQ T H m) := by
  simp [fitStore, fitσ₃]

theorem fitStore_3 (T : Prog) (H m : ℕ) :
    fitStore T H m 3 = loOf m (clampQ T H m) (rowsOf m (clampQ T H m)) := by
  simp [fitStore]

/-! **Values** -/

variable {C : SepCfg} (P : NextPrimeProg)

/-- Above the threshold the clamp keeps the prime: `q < 2 m`. -/
theorem fitQ_lt {m : ℕ} (hm : C.X₀ * C.H ≤ m) : fitQ m hm < 2 * m := by
  have h := (fitQ_spec m hm).2.2.2
  have h1 := le_div_H hm
  have h2 : m / C.H ≤ m := Nat.div_le_self _ _
  have := C.hX₀
  omega

theorem clampQ_eq {m : ℕ} (hm : C.X₀ * C.H ≤ m) : clampQ P.prog C.H m = fitQ m hm := by
  have hx := C.hX₀.trans (le_div_H hm)
  have e : P.prog.eval [m / C.H] = fitQ m hm :=
    P.eval_eq _ hx (PrimeGap.exists_prime_five_mod_eight_nat hx)
  have := fitQ_lt hm
  unfold clampQ
  simp only [e, show fitQ m hm < m + m by omega, ↓reduceIte]

theorem rowsOf_eq {m : ℕ} (hm : C.X₀ * C.H ≤ m) : rowsOf m (fitQ m hm) = fitR m hm := by
  unfold rowsOf fitR; rw [Nat.two_mul]

theorem loOf_eq {m : ℕ} (hm : C.X₀ * C.H ≤ m) :
    loOf m (fitQ m hm) (fitR m hm) = fitLo m hm := by
  unfold loOf fitLo; rw [Nat.two_mul]

theorem fitQProg_eval {m : ℕ} (hm : C.X₀ * C.H ≤ m) :
    (fitQProg P.prog C.H).eval [m] = fitQ m hm := by
  simp only [Prog.eval, fitQProg, Prog.run_seq, Prog.run_set, fitCore_run, Function.update_self,
    Expr.val, fitStore_1, clampQ_eq P hm]

theorem fitRProg_eval {m : ℕ} (hm : C.X₀ * C.H ≤ m) :
    (fitRProg P.prog C.H).eval [m] = fitR m hm := by
  simp only [Prog.eval, fitRProg, Prog.run_seq, Prog.run_set, fitCore_run, Function.update_self,
    Expr.val, fitStore_2, clampQ_eq P hm, rowsOf_eq hm]

theorem fitLoProg_eval {m : ℕ} (hm : C.X₀ * C.H ≤ m) :
    (fitLoProg P.prog C.H).eval [m] = fitLo m hm := by
  simp only [Prog.eval, fitLoProg, Prog.run_seq, Prog.run_set, fitCore_run, Function.update_self,
    Expr.val, fitStore_3, clampQ_eq P hm, rowsOf_eq hm, loOf_eq hm]

/-! **Bounds** -/

theorem fitR_le_two_mul {m : ℕ} (hm : C.X₀ * C.H ≤ m) : fitR m hm ≤ 2 * m := by
  have hb := (fitR_bounds m hm).2
  have : fitR m hm ≤ fitR m hm * (fitQ m hm + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have := fitR_pos m hm
  by_contra h
  have : (2 * m + 1) * 2 ≤ fitR m hm * (fitQ m hm + 1) :=
    Nat.mul_le_mul (by omega) (by have := (fitQ_spec m hm).2.2.1; omega)
  have := fitQ_lt hm
  omega

theorem fitLo_le {m : ℕ} (hm : C.X₀ * C.H ≤ m) : fitLo m hm ≤ fitQ m hm :=
  Nat.lt_succ_iff.mp (fitLo_lt m hm)

theorem size_le_succ_of_le {x m : ℕ} (h : x ≤ 2 * m) : x.size ≤ m.size + 1 := by
  rw [Nat.size_le, Nat.pow_succ]
  have := Nat.lt_size_self m
  omega

theorem size_fitQ_le {m : ℕ} (hm : C.X₀ * C.H ≤ m) : (fitQ m hm).size ≤ m.size + 1 :=
  size_le_succ_of_le (fitQ_lt hm).le

theorem size_fitR_le {m : ℕ} (hm : C.X₀ * C.H ≤ m) : (fitR m hm).size ≤ m.size + 1 :=
  size_le_succ_of_le (fitR_le_two_mul hm)

theorem size_fitLo_le {m : ℕ} (hm : C.X₀ * C.H ≤ m) : (fitLo m hm).size ≤ m.size + 1 :=
  size_le_succ_of_le ((fitLo_le hm).trans (fitQ_lt hm).le)

/-- The rows are also at most `2 H`, a constant: `(fitR m).size ≤ (2 H).size`. -/
theorem size_fitR_le_H {m : ℕ} (hm : C.X₀ * C.H ≤ m) : (fitR m hm).size ≤ (2 * C.H).size :=
  Nat.size_le_size (fitR_le m hm)

/-! **The branch of `SepCfg.net`** -/

/-- `[y ≤ x]`, as `1 - [x < y]`. -/
def geExpr (x y : Expr) : Expr := .sub (.lit 1) (.lt x y)

/-- On `[m, a, b]`: `1` if `X₀ H ≤ m` and `γmin ≤ a / b` (as `num · b ≤ den · a`), else `0`. -/
def sepSelExpr (C : SepCfg) : Expr :=
  .mul (geExpr (.reg 0) (.lit (C.X₀ * C.H)))
    (geExpr (.mul (.lit C.γmin.den) (.reg 1)) (.mul (.lit C.γmin.num.toNat) (.reg 2)))

/-- The branch selector of `SepCfg.net`, on inputs `[m, a, b]`. -/
def sepSelProg (C : SepCfg) : Prog := .set 0 (sepSelExpr C)

/-- `γmin ≤ a / b` by cross-multiplication. -/
theorem γmin_le_div_iff {a b : ℕ} (hb : 0 < b) :
    C.γmin ≤ (a : ℚ) / b ↔ C.γmin.num.toNat * b ≤ C.γmin.den * a := by
  have hn : 0 ≤ C.γmin.num := Rat.num_nonneg.mpr C.hγmin.le
  have hd : (0 : ℚ) < C.γmin.den := by exact_mod_cast C.γmin.den_pos
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have e : (C.γmin.num.toNat : ℚ) = C.γmin.num := by exact_mod_cast Int.toNat_of_nonneg hn
  conv_lhs => rw [← Rat.num_div_den C.γmin]
  rw [div_le_div_iff₀ hd hbq, ← e, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le, Nat.mul_comm a]

theorem sepSelProg_eval_raw (m a b : ℕ) : (sepSelProg C).eval [m, a, b] =
    if C.X₀ * C.H ≤ m ∧ C.γmin.num.toNat * b ≤ C.γmin.den * a then 1 else 0 := by
  have h0 : Store.ofList [m, a, b] 0 = m := rfl
  have h1 : Store.ofList [m, a, b] 1 = a := rfl
  have h2 : Store.ofList [m, a, b] 2 = b := rfl
  simp only [Prog.eval, sepSelProg, Prog.run_set, Function.update_self, sepSelExpr, geExpr,
    Expr.val, h0, h1, h2]
  split_ifs <;> omega

/-- The selector's value, for any `γₑ` that is `a / b` with `0 < b` whenever `X₀ H ≤ m` (so
    `a, b` are free below the threshold, e.g. at `m = 0`). -/
theorem sepSelProg_eval {m a b : ℕ} {γₑ : ℚ} (hγ : C.X₀ * C.H ≤ m → 0 < b ∧ γₑ = a / b) :
    (sepSelProg C).eval [m, a, b] = if C.γmin ≤ γₑ ∧ C.X₀ * C.H ≤ m then 1 else 0 := by
  rw [sepSelProg_eval_raw]
  by_cases hm : C.X₀ * C.H ≤ m
  · obtain ⟨hb, rfl⟩ := hγ hm
    simp only [hm, true_and, and_true, γmin_le_div_iff hb]
  · simp only [hm, false_and, and_false, ↓reduceIte]

/-- The selector picks the branch of `SepCfg.net`: on `1` the fitted network, on `0` a
    bitonic sort. -/
theorem net_of_sel {m a b : ℕ} {γₑ : ℚ} (hγ : C.X₀ * C.H ≤ m → 0 < b ∧ γₑ = a / b) :
    ((sepSelProg C).eval [m, a, b] = 1 ∧ ∃ hm : C.X₀ * C.H ≤ m, C.net γₑ m = fitNet (C := C) m hm) ∨
      ((sepSelProg C).eval [m, a, b] = 0 ∧ C.net γₑ m = bitonicNetwork (2 * m)) := by
  rw [sepSelProg_eval hγ]
  unfold SepCfg.net
  by_cases hg : C.γmin ≤ γₑ
  · by_cases hm : C.X₀ * C.H ≤ m
    · exact .inl ⟨by simp [hg, hm], hm, by simp only [hg, ↓reduceIte, hm, dite_true]⟩
    · exact .inr ⟨by simp [hm], by simp only [hg, ↓reduceIte, hm, dite_false]⟩
  · exact .inr ⟨by simp [hg], by simp only [hg, ↓reduceIte]⟩

/-- The bag tree's `γₑ = effectiveGamma γ cap (2m)` as the selector's inputs: if
    `γ · cap = a / d` with `0 < d`, the selector on `[m, a, d · 2m]` picks the branch of
    `SepCfg.net γₑ m`. -/
theorem sepSelProg_eval_eff {γ cap : ℚ} {m a d : ℕ} (hd : 0 < d) (h : γ * cap = a / d) :
    (sepSelProg C).eval [m, a, d * (2 * m)] =
      if C.γmin ≤ effectiveGamma γ cap (2 * m) ∧ C.X₀ * C.H ≤ m then 1 else 0 := by
  refine sepSelProg_eval fun hm ↦ ?_
  have hm0 : 0 < m := by
    have := C.H_pos; have := C.hX₀
    exact lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hm
  refine ⟨Nat.mul_pos hd (by omega), ?_⟩
  unfold effectiveGamma
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)), h]
  push_cast
  rw [div_div]

end Uniform

end
