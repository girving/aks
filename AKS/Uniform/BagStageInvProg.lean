module
/-
  # The Inverse of the Bag Placement Oracle: Program and Value

  `invProg C F` on `[k, t, l, x, r]` computes `invSpec p k t l x r` (`invProg_eval`), the wire
  of rank `r` in bag `(l, x)` after `t` stages: `l` passes down the ancestors of `(l, x)`, as in
  `aProg`, adding each ancestor's `A` (a left turn) or `A + L + M` (a right turn) to the subtree
  start, then the three cases of `invSpec`. It reuses `ownProg` and `nProg` of the oracle
  (`BagPlaceProg.lean`), with the oracle's register layout: `3 = cl`, `4 = cx`, `5` the subtree
  start, `7 = L`, `9 = A`, `10 = M`; the inputs `x, r` move to registers `11, 12`, and
  `13 = 2^(l - cl)`, `14` the next bit of `x`.
-/

public import AKS.Uniform.BagStageInv
public import AKS.Uniform.BagPlaceDesc
public import AKS.Uniform.LPSCost

@[expose] public section

namespace Uniform

namespace BagPlace

/-- Move `x, r` to registers `11, 12` and start at the root. -/
def invInit : Prog :=
  .seq (.set 11 (.reg 3)) (.seq (.set 12 (.reg 4)) (.seq (.set 3 (.lit 0))
    (.seq (.set 5 (.lit 0)) (.set 13 (.lit 1)))))

/-- Doubling register `13`. -/
def dbl13 : Prog := .set 13 (.add (.reg 13) (.reg 13))

/-- The end of a pass: the subtree start, the level and the index move to the child. -/
def invTail : Prog :=
  .seq (.set 5 (.add (.add (.reg 5) (.reg 9)) (.mul (.reg 14) (.add (.reg 7) (.reg 10)))))
  (.seq (.set 3 (.add (.reg 3) (.lit 1))) (.set 4 (.add (.mul (.lit 2) (.reg 4)) (.reg 14))))

/-- One pass down the ancestors. -/
def invBody (C F : Prog) : Prog :=
  .seq (.set 13 (.div (.reg 13) (.lit 2)))
  (.seq (.set 14 (.mod (.div (.reg 11) (.reg 13)) (.lit 2)))
  (.seq (.call (nProg C) [.reg 0, .reg 1, .add (.reg 3) (.lit 1)] 7)
  (.seq (ownProg C F) invTail)))

/-- The three cases of `invSpec`. -/
def invFin : Prog :=
  .ite (.lt (.reg 12) (.reg 9)) (.set 0 (.add (.reg 5) (.reg 12)))
    (.ite (.lt (.reg 12) (.add (.reg 9) (.reg 10))) (.set 0 (.add (.add (.reg 5) (.reg 7)) (.reg 12)))
      (.set 0 (.add (.add (.reg 5) (.mul (.lit 2) (.reg 7))) (.reg 12))))

/-- The last bag: its `L`, `A`, `M`, then the three cases. -/
def invLast (C F : Prog) : Prog :=
  .seq (.call (nProg C) [.reg 0, .reg 1, .add (.reg 3) (.lit 1)] 7) (.seq (ownProg C F) invFin)

/-- The inverse of the oracle on `[k, t, l, x, r]`. -/
def invProg (C F : Prog) : Prog :=
  .seq invInit (.seq (.loop (.reg 2) dbl13)
  (.seq (.set 4 (.div (.reg 11) (.reg 13))) (.seq (.loop (.reg 2) (invBody C F)) (invLast C F))))

variable {p : Params} (CP : CardProg p) (FP : FringeProg p)

/-- The store after `j` passes down the ancestors. -/
def IInv (p : Params) (k t l x r j : ℕ) (s : Store) : Prop :=
  s 0 = k ∧ s 1 = t ∧ s 2 = l ∧ s 11 = x ∧ s 12 = r ∧ s 3 = j ∧ s 4 = x / 2 ^ (l - j) ∧
    s 13 = 2 ^ (l - j) ∧ s 5 = subStart p k t j (x / 2 ^ (l - j))

theorem invTail_run (s : Store) :
    let u := (invTail.run s).1
    u 5 = s 5 + s 9 + s 14 * (s 7 + s 10) ∧ u 3 = s 3 + 1 ∧ u 4 = 2 * s 4 + s 14 ∧
      ∀ i, i ≠ 3 → i ≠ 4 → i ≠ 5 → u i = s i := by
  refine ⟨?_, ?_, ?_, fun i h3 h4 h5 ↦ ?_⟩ <;>
    simp [invTail, Prog.run_seq, Prog.run_set, Expr.val, *]

theorem div_pow_succ (x m : ℕ) : x / 2 ^ m / 2 = x / 2 ^ (m + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

theorem invBody_inv {k t l x r j : ℕ} (hj : j < l) {s : Store} (h : IInv p k t l x r j s) :
    IInv p k t l x r (j + 1) ((invBody CP.prog FP.prog).run s).1 := by
  obtain ⟨h0, h1, h2, h11, h12, h3, h4, h13, h5⟩ := h
  have hp : s 13 / 2 = 2 ^ (l - (j + 1)) := by rw [h13, pow_div_two (by omega)]; congr 1
  set y := x / 2 ^ (l - (j + 1)) with hy
  have hy2 : y / 2 = x / 2 ^ (l - j) := by
    rw [hy, div_pow_succ]; congr 2; omega
  set s₁ := ((Prog.set 13 (.div (.reg 13) (.lit 2))).run s).1 with hs₁
  set s₂ := ((Prog.set 14 (.mod (.div (.reg 11) (.reg 13)) (.lit 2))).run s₁).1 with hs₂
  set s₃ := ((Prog.call (nProg CP.prog) [.reg 0, .reg 1, .add (.reg 3) (.lit 1)] 7).run s₂).1
    with hs₃
  have g1 : ∀ i, i ≠ 13 → s₁ i = s i := fun i hi ↦ by
    simp [hs₁, Prog.run_set, Function.update_of_ne hi]
  have g1' : s₁ 13 = 2 ^ (l - (j + 1)) := by simp [hs₁, Prog.run_set, Expr.val, hp]
  have g2 : ∀ i, i ≠ 14 → s₂ i = s₁ i := fun i hi ↦ by
    simp [hs₂, Prog.run_set, Function.update_of_ne hi]
  have g2' : s₂ 14 = y % 2 := by
    simp [hs₂, Prog.run_set, Expr.val, g1', g1 11 (by omega), h11, hy]
  have g3 : ∀ i, i ≠ 7 → s₃ i = s₂ i := fun i hi ↦ call_fst_ne hi
  have g3' : s₃ 7 = bagN p k t (j + 1) := by
    rw [hs₃, call_fst_self]
    simp [Expr.val, g2 0 (by omega), g2 1 (by omega), g2 3 (by omega), g1 0 (by omega),
      g1 1 (by omega), g1 3 (by omega), h0, h1, h3, nProg_eval]
  have e : ∀ i, i ≠ 7 → i ≠ 13 → i ≠ 14 → s₃ i = s i := fun i a b c ↦ by
    rw [g3 i a, g2 i c, g1 i b]
  obtain ⟨ou, o9, o10⟩ := ownProg_run CP FP (s := s₃) (k := k) (t := t) (cl := j)
    (cx := x / 2 ^ (l - j)) (by rw [e 0 (by omega) (by omega) (by omega), h0])
    (by rw [e 1 (by omega) (by omega) (by omega), h1])
    (by rw [e 3 (by omega) (by omega) (by omega), h3])
    (by rw [e 4 (by omega) (by omega) (by omega), h4])
  set s₄ := ((ownProg CP.prog FP.prog).run s₃).1 with hs₄
  have f : ∀ i, i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 13 → i ≠ 14 → s₄ i = s i :=
    fun i a b c d g h ↦ by rw [ou i b c d, e i a g h]
  have f7 : s₄ 7 = bagN p k t (j + 1) := by rw [ou 7 (by omega) (by omega) (by omega), g3']
  have f13 : s₄ 13 = 2 ^ (l - (j + 1)) := by
    rw [ou 13 (by omega) (by omega) (by omega), g3 13 (by omega), g2 13 (by omega), g1']
  have f14 : s₄ 14 = y % 2 := by
    rw [ou 14 (by omega) (by omega) (by omega), g3 14 (by omega), g2']
  have hrun : ((invBody CP.prog FP.prog).run s).1 = (invTail.run s₄).1 := rfl
  rw [hrun]
  obtain ⟨u5, u3, u4, u⟩ := invTail_run s₄
  have m2 : y % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have f' : ∀ i, i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 13 → i ≠ 14 →
      (invTail.run s₄).1 i = s i := fun i a b c d g h m n o ↦ by rw [u i a b c, f i d g h m n o]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f' 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h0]
  · rw [f' 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1]
  · rw [f' 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2]
  · rw [f' 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h11]
  · rw [f' 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h12]
  · rw [u3, f 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h3]
  · rw [u4, f14, f 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h4, ← hy2]
    omega
  · rw [u 13 (by omega) (by omega) (by omega), f13]
  · rw [u5, f14, f7, o9, o10, f 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h5,
      subStart_succ, hy2]
    unfold ownA ownM
    rcases Nat.mod_two_eq_zero_or_one y with hb | hb
    · rw [hb]; simp
    · rw [hb]; simp; omega

theorem dbl13_inv {k t l x r j : ℕ} {s : Store}
    (h : s 0 = k ∧ s 1 = t ∧ s 2 = l ∧ s 11 = x ∧ s 12 = r ∧ s 3 = 0 ∧ s 5 = 0 ∧ s 13 = 2 ^ j) :
    let s' := (dbl13.run s).1
    s' 0 = k ∧ s' 1 = t ∧ s' 2 = l ∧ s' 11 = x ∧ s' 12 = r ∧ s' 3 = 0 ∧ s' 5 = 0 ∧
      s' 13 = 2 ^ (j + 1) := by
  obtain ⟨h0, h1, h2, h11, h12, h3, h5, h13⟩ := h
  simp [dbl13, Prog.run_set, Expr.val, h0, h1, h2, h11, h12, h3, h5, h13, pow_succ, Nat.mul_two]

/-- The store after the initialization and the doubling loop. -/
theorem inv_start (k t l x r : ℕ) :
    let s := ((Prog.loop (.reg 2) dbl13).run (invInit.run (Store.ofList [k, t, l, x, r])).1).1
    s 0 = k ∧ s 1 = t ∧ s 2 = l ∧ s 11 = x ∧ s 12 = r ∧ s 3 = 0 ∧ s 5 = 0 ∧ s 13 = 2 ^ l := by
  have hl := loop_inv (.reg 2) dbl13
    (fun j s ↦ s 0 = k ∧ s 1 = t ∧ s 2 = l ∧ s 11 = x ∧ s 12 = r ∧ s 3 = 0 ∧ s 5 = 0 ∧
      s 13 = 2 ^ j)
    (invInit.run (Store.ofList [k, t, l, x, r])).1 (fun _ _ _ h ↦ dbl13_inv h)
    (by simp [invInit, Prog.run_seq, Prog.run_set, Expr.val, Store.ofList])
  have hv : Expr.val (invInit.run (Store.ofList [k, t, l, x, r])).1 (.reg 2) = l := by
    simp [invInit, Prog.run_seq, Prog.run_set, Expr.val, Store.ofList]
  rw [hv] at hl
  exact hl

theorem inv_init_inv (k t l x r : ℕ) :
    IInv p k t l x r 0 ((Prog.set 4 (.div (.reg 11) (.reg 13))).run
      ((Prog.loop (.reg 2) dbl13).run (invInit.run (Store.ofList [k, t, l, x, r])).1).1).1 := by
  obtain ⟨h0, h1, h2, h11, h12, h3, h5, h13⟩ := inv_start k t l x r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Prog.run_set, Expr.val, h0, h1, h2, h11, h12, h3, h5, h13, subStart]

theorem invFin_eval {s : Store} {S L A M r : ℕ} (h5 : s 5 = S) (h7 : s 7 = L) (h9 : s 9 = A)
    (h10 : s 10 = M) (h12 : s 12 = r) :
    (invFin.run s).1 0 =
      S + if r < A then r else if r < A + M then L + r else 2 * L + r := by
  by_cases c1 : r < A
  · simp [invFin, Prog.run_ite, Prog.run_set, Expr.val, h5, h9, h12, c1]
  by_cases c2 : r < A + M
  · simp [invFin, Prog.run_ite, Prog.run_set, Expr.val, h5, h7, h9, h10, h12, c1, c2]; omega
  · simp [invFin, Prog.run_ite, Prog.run_set, Expr.val, h5, h7, h9, h10, h12, c1, c2]; omega

theorem invLast_eval {k t l x r : ℕ} {s : Store} (h : IInv p k t l x r l s) :
    ((invLast CP.prog FP.prog).run s).1 0 = invSpec p k t l x r := by
  obtain ⟨h0, h1, h2, h11, h12, h3, h4, h13, h5⟩ := h
  rw [Nat.sub_self, pow_zero, Nat.div_one] at h4 h5
  set s₃ := ((Prog.call (nProg CP.prog) [.reg 0, .reg 1, .add (.reg 3) (.lit 1)] 7).run s).1
    with hs₃
  have g3 : ∀ i, i ≠ 7 → s₃ i = s i := fun i hi ↦ call_fst_ne hi
  have g3' : s₃ 7 = bagN p k t (l + 1) := by
    rw [hs₃, call_fst_self]; simp [Expr.val, h0, h1, h3, nProg_eval]
  obtain ⟨ou, o9, o10⟩ := ownProg_run CP FP (s := s₃) (k := k) (t := t) (cl := l) (cx := x)
    (by rw [g3 0 (by omega), h0]) (by rw [g3 1 (by omega), h1]) (by rw [g3 3 (by omega), h3])
    (by rw [g3 4 (by omega), h4])
  set s₄ := ((ownProg CP.prog FP.prog).run s₃).1 with hs₄
  have f5 : s₄ 5 = subStart p k t l x := by rw [ou 5 (by omega) (by omega) (by omega), g3 5 (by omega), h5]
  have f7 : s₄ 7 = bagN p k t (l + 1) := by rw [ou 7 (by omega) (by omega) (by omega), g3']
  have f12 : s₄ 12 = r := by rw [ou 12 (by omega) (by omega) (by omega), g3 12 (by omega), h12]
  have o9' : s₄ 9 = ownA p k t l x := o9
  have o10' : s₄ 10 = ownM p k t l := o10
  have key := invFin_eval f5 f7 o9' o10' f12
  have hrun : ((invLast CP.prog FP.prog).run s).1 = (invFin.run s₄).1 := by
    simp only [invLast, Prog.run_seq]; rw [← hs₃, ← hs₄]
  rw [hrun, key, invSpec]

theorem invProg_eval (k t l x r : ℕ) :
    (invProg CP.prog FP.prog).eval [k, t, l, x, r] = invSpec p k t l x r := by
  set σ := ((Prog.set 4 (.div (.reg 11) (.reg 13))).run
      ((Prog.loop (.reg 2) dbl13).run (invInit.run (Store.ofList [k, t, l, x, r])).1).1).1 with hσ
  have h0 := inv_init_inv (p := p) k t l x r
  rw [← hσ] at h0
  have hl := loop_inv (.reg 2) (invBody CP.prog FP.prog) (IInv p k t l x r) σ
    (fun j hj _ h ↦ invBody_inv CP FP (by have := h0.2.2.1; simp only [Expr.val] at hj; omega) h) h0
  have hv : Expr.val σ (.reg 2) = l := h0.2.2.1
  rw [hv] at hl
  unfold Prog.eval invProg
  simp only [Prog.run_seq]
  rw [← hσ]
  exact invLast_eval CP FP hl

end BagPlace

end Uniform

end
