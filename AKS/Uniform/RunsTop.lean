module
/-
  # The Run Merger's Programs: Partner and Depth

  `posValProg` follows a label through the layers (`posVal`), one bitonic partner and two state
  bits per layer. `labelProg` finds the label at a slot by binary search (`labelVal`).
  `mergerPartnerProg` combines them into `mergerPartnerVal` from inputs `D, R, a, l, N, w, τ`
  with `N = 2^(a + l)`, and `mergerDepthProg` gives the number of layers.
-/

public import AKS.Uniform.RunsProg

@[expose] public section

namespace Uniform

variable {D R a l : ℕ}

theorem size_two_pow_sub_one (k : ℕ) : (2 ^ k - 1).size = k := by
  rw [← clog_two_eq_size, Nat.clog_pow _ _ (by norm_num)]

/-- Whether the label stays, as `0` or `1`. -/
theorem stay_iff (c p : Prop) [Decidable c] [Decidable p] (b₁ b₀ : Bool) :
    ((if c then 1 else 0) * b₁.toNat + (1 - (if c then 1 else 0)) * ((if p then 1 else 0) *
      (1 - b₀.toNat)) ≠ 0) ↔ (if c then b₁ else (decide p && !b₀)) = true := by
  by_cases hc : c <;> by_cases hp : p <;> cases b₁ <;> cases b₀ <;> simp [hc, hp]

/-! **Following a label** -/

/-- Whether the label stays, from registers `6 = u`, `9 = v`, `10, 11` the two state bits. -/
def stayE : Expr :=
  .add (.mul (.lt (.reg 6) (.reg 9)) (.reg 10))
    (.mul (.sub (.lit 1) (.lt (.reg 6) (.reg 9)))
      (.mul (.lt (.lit 0) (.reg 4)) (.sub (.lit 1) (.reg 11))))

/-- One layer: `9 = v` the slot across, `10, 11` the state bits there for `r` and `r - 1`,
    `12` whether the label stays; then `6 = u` moves to `v` unless it stays, and `8 = j` steps. -/
def posBody : Prog :=
  .seq (.call bitonicPartnerProg [.reg 3, .reg 6, .add (triE (.reg 1)) (.reg 8)] 9)
  (.seq (.set 9 (.sub (.reg 9) (.lit 1)))
  (.seq (.call stateBitProg [.reg 0, .reg 4, .reg 1, .reg 2, .reg 8, .reg 9] 10)
  (.seq (.call stateBitProg [.reg 0, .sub (.reg 4) (.lit 1), .reg 1, .reg 2, .reg 8, .reg 9] 11)
  (.seq (.set 12 stayE)
  (.seq (.ite (.reg 12) .skip (.set 6 (.reg 9)))
  (.set 8 (.add (.reg 8) (.lit 1))))))))

/-- `posVal D a l r τ` from inputs `D, a, l, N, r, τ`. Registers: `7 = 2^a`, `6 = u`, `8 = j`. -/
def posValProg : Prog :=
  .seq (.call pow2Prog [.reg 1] 7)
  (.seq (.set 6 (.add (.mul (.mod (.reg 4) (.reg 0)) (.reg 7)) (.div (.reg 4) (.reg 0))))
  (.seq (.set 8 (.lit 0))
  (.seq (.loop (.reg 5) posBody)
  (.set 0 (.reg 6)))))

/-- The registers `posBody` keeps: the inputs, `u = posVal j` and `j`. -/
def PosInv (D a l N r τ j : ℕ) (σ : Store) : Prop :=
  σ 0 = D ∧ σ 1 = a ∧ σ 2 = l ∧ σ 3 = N ∧ σ 4 = r ∧ σ 5 = τ ∧ σ 6 = posVal D a l r j ∧ σ 8 = j

theorem posBody_step {N r τ j : ℕ} (hN : N = 2 ^ (a + l)) (hj : j < (runsMasks a l).length)
    (hu : posVal D a l r j < 2 ^ (a + l)) {σ : Store} (h : PosInv D a l N r τ j σ) :
    PosInv D a l N r τ (j + 1) (posBody.run σ).1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8⟩ := h
  set u := posVal D a l r j
  set v := u ^^^ mergeMask a l j
  set b₁ := stateBit D r a l j v
  set b₀ := stateBit D (r - 1) a l j v
  set σ₁ := Function.update σ 9 (v + 1)
  set σ₂ := Function.update σ₁ 9 v
  set σ₃ := Function.update σ₂ 10 b₁.toNat
  set σ₄ := Function.update σ₃ 11 b₀.toNat
  have e1 : ((Prog.call bitonicPartnerProg [.reg 3, .reg 6, .add (triE (.reg 1)) (.reg 8)] 9).run
      σ).1 = σ₁ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val, triE_val, h1, h3, h6, h8]
    rw [bitonicPartnerProg_eval, hN, size_two_pow_sub_one, bitonicPartnerVal_runs hj ⟨u, hu⟩]
  have e2 : ((Prog.set 9 (.sub (.reg 9) (.lit 1))).run σ₁).1 = σ₂ := by
    simp only [Prog.run_set, Expr.val]
    rw [show σ₁ 9 = v + 1 by simp [σ₁], Nat.add_sub_cancel]
  have q : ∀ i, i ≠ 9 → σ₂ i = σ i := fun i hi ↦ by simp [σ₂, σ₁, hi]
  have e3 : ((Prog.call stateBitProg [.reg 0, .reg 4, .reg 1, .reg 2, .reg 8, .reg 9] 10).run
      σ₂).1 = σ₃ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val, q 0 (by omega), q 4 (by omega),
      q 1 (by omega), q 2 (by omega), q 8 (by omega), h0, h4, h1, h2, h8,
      show σ₂ 9 = v by simp [σ₂]]
    rw [stateBitProg_eval _ hj]
  have e4 : ((Prog.call stateBitProg [.reg 0, .sub (.reg 4) (.lit 1), .reg 1, .reg 2, .reg 8, .reg 9]
      11).run σ₃).1 = σ₄ := by
    rw [Prog.run_call']
    have q' : ∀ i, i ≠ 9 → i ≠ 10 → σ₃ i = σ i := fun i h9 h10 ↦ by simp [σ₃, h10, q i h9]
    simp only [List.map_cons, List.map_nil, Expr.val, q' 0 (by omega) (by omega),
      q' 4 (by omega) (by omega), q' 1 (by omega) (by omega), q' 2 (by omega) (by omega),
      q' 8 (by omega) (by omega), h0, h4, h1, h2, h8,
      show σ₃ 9 = v by simp [σ₃, σ₂]]
    rw [stateBitProg_eval _ hj]
  have rr : ∀ i, i ≠ 9 → i ≠ 10 → i ≠ 11 → σ₄ i = σ i := fun i h9 h10 h11 ↦ by
    simp [σ₄, σ₃, h10, h11, q i h9]
  have s6 : σ₄ 6 = u := by rw [rr 6 (by omega) (by omega) (by omega), h6]
  have s9 : σ₄ 9 = v := by simp [σ₄, σ₃, σ₂]
  have s10 : σ₄ 10 = b₁.toNat := by simp [σ₄, σ₃]
  have s11 : σ₄ 11 = b₀.toNat := by simp [σ₄]
  have s4 : σ₄ 4 = r := by rw [rr 4 (by omega) (by omega) (by omega), h4]
  set c := (if u < v then b₁ else (decide (0 < r) && !b₀))
  have hstay : (stayE.val σ₄ ≠ 0) ↔ c = true := by
    simp only [stayE, Expr.val, s6, s9, s10, s11, s4]
    exact stay_iff _ _ _ _
  have hnext : posVal D a l r (j + 1) = if c = true then u else v := by
    show posStep D a l r j u = _
    unfold posStep
    rfl
  simp only [posBody, Prog.run_seq]
  rw [e1, e2, e3, e4]
  simp only [Prog.run_set, Prog.run_ite, Expr.val]
  set σ₅ := Function.update σ₄ 12 (stayE.val σ₄)
  have t12 : σ₅ 12 = stayE.val σ₄ := by simp [σ₅]
  have t : ∀ i, i ≠ 12 → σ₅ i = σ₄ i := fun i hi ↦ by simp [σ₅, hi]
  simp only [t12]
  by_cases hc : c = true
  · have hs : stayE.val σ₄ ≠ 0 := hstay.mpr hc
    simp only [hs, ne_eq, not_false_eq_true, ↓reduceIte, Prog.run]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Function.update_apply,
        Nat.reduceEqDiff, ↓reduceIte, t 0 (by omega), t 1 (by omega), t 2 (by omega),
        t 3 (by omega), t 4 (by omega), t 5 (by omega), t 6 (by omega), t 8 (by omega),
        rr 0 (by omega) (by omega) (by omega), rr 1 (by omega) (by omega) (by omega),
        rr 2 (by omega) (by omega) (by omega), rr 3 (by omega) (by omega) (by omega),
        rr 4 (by omega) (by omega) (by omega), rr 5 (by omega) (by omega) (by omega),
        rr 6 (by omega) (by omega) (by omega), rr 8 (by omega) (by omega) (by omega),
        h0, h1, h2, h3, h4, h5, h6, h8, hnext, hc]
  · have hs : stayE.val σ₄ = 0 := by
      by_contra hs; exact hc (hstay.mp hs)
    simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Function.update_apply,
        Nat.reduceEqDiff, ↓reduceIte, t 0 (by omega), t 1 (by omega), t 2 (by omega),
        t 3 (by omega), t 4 (by omega), t 5 (by omega), t 8 (by omega),
        t 9 (by omega), s9,
        rr 0 (by omega) (by omega) (by omega), rr 1 (by omega) (by omega) (by omega),
        rr 2 (by omega) (by omega) (by omega), rr 3 (by omega) (by omega) (by omega),
        rr 4 (by omega) (by omega) (by omega), rr 5 (by omega) (by omega) (by omega),
        rr 8 (by omega) (by omega) (by omega),
        h0, h1, h2, h3, h4, h5, h8, hnext, hc, Bool.false_eq_true]

theorem posValProg_eval {N r τ : ℕ} (hD : D ≤ 2 ^ l) (hR : R ≤ D * 2 ^ a) (hr : r < R)
    (hN : N = 2 ^ (a + l)) (hτ : τ ≤ (runsMasks a l).length) :
    posValProg.eval [D, a, l, N, r, τ] = posVal D a l r τ := by
  set σ := Store.ofList [D, a, l, N, r, τ]
  set σ₁ := Function.update σ 7 (2 ^ a)
  set σ₂ := Function.update σ₁ 6 (posStart D a r)
  set σ₃ := Function.update σ₂ 8 0
  have e1 : ((Prog.call pow2Prog [.reg 1] 7).run σ).1 = σ₁ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val]
    rw [show σ 1 = a from rfl, pow2Prog_eval]
  have e2 : ((Prog.set 6 (.add (.mul (.mod (.reg 4) (.reg 0)) (.reg 7)) (.div (.reg 4) (.reg 0)))).run
      σ₁).1 = σ₂ := by
    simp only [Prog.run_set, Expr.val]
    rw [show σ₁ 4 = r from rfl, show σ₁ 0 = D from rfl, show σ₁ 7 = 2 ^ a by simp [σ₁]]
    rfl
  have inv0 : PosInv D a l N r τ 0 σ₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [σ₃, σ₂, σ₁, σ, Store.ofList, posVal]
  have hinv : ∀ j ≤ τ, PosInv D a l N r τ j ((fun σ ↦ (posBody.run σ).1)^[j] σ₃) := by
    intro j hj
    induction j with
    | zero => exact inv0
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact posBody_step hN (by omega) (mergerPlace_posVal hD hR hr j (by omega)).1 (ih (by omega))
  simp only [Prog.eval, posValProg, Prog.run_seq]
  rw [e1, e2]
  simp only [Prog.run_set, Prog.run_loop, Expr.val]
  rw [Prog.iter_fst _ (fun σ ↦ (posBody.run σ).1) (fun _ ↦ rfl)]
  simp only [Function.update_self]
  exact (hinv τ le_rfl).2.2.2.2.2.2.1

/-! **The label at a slot** -/

/-- One step of the search: `8 = mid`, `9` the state bit there; registers `6, 7 = lo, hi`. -/
def bsBody : Prog :=
  .ite (.lt (.reg 6) (.reg 7))
    (.seq (.set 8 (.div (.add (.reg 6) (.reg 7)) (.lit 2)))
    (.seq (.call stateBitProg [.reg 0, .reg 8, .reg 2, .reg 3, .reg 4, .reg 5] 9)
      (.ite (.reg 9) (.set 6 (.add (.reg 8) (.lit 1))) (.set 7 (.reg 8)))))
    .skip

/-- `labelVal D R a l τ s` from inputs `D, R, a, l, τ, s`, by `size R` search steps. -/
def labelProg : Prog :=
  .seq (.set 6 (.lit 0))
  (.seq (.set 7 (.reg 1))
  (.seq (.loop (.size (.reg 1)) bsBody)
  (.ite (.lt (.reg 6) (.reg 1)) (.set 0 (.add (.reg 6) (.lit 1))) (.set 0 (.lit 0)))))

/-- The registers `bsBody` keeps: the inputs and the range `p`. -/
def BsInv (D R a l τ s : ℕ) (p : ℕ × ℕ) (σ : Store) : Prop :=
  σ 0 = D ∧ σ 1 = R ∧ σ 2 = a ∧ σ 3 = l ∧ σ 4 = τ ∧ σ 5 = s ∧ σ 6 = p.1 ∧ σ 7 = p.2

theorem bsBody_step {τ s : ℕ} (hτ : τ < (runsMasks a l).length) {p : ℕ × ℕ} {σ : Store}
    (h : BsInv D R a l τ s p σ) :
    BsInv D R a l τ s (bsStep (fun t ↦ stateBit D t a l τ s) p) (bsBody.run σ).1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold bsStep
  simp only [bsBody, Prog.run_ite, Expr.val, h6, h7]
  by_cases hp : p.1 < p.2
  · simp only [hp, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, Prog.run_seq, Prog.run_set,
      Expr.val, h6, h7]
    set m := (p.1 + p.2) / 2
    set σ₁ := Function.update σ 8 m
    have q : ∀ i, i ≠ 8 → σ₁ i = σ i := fun i hi ↦ by simp [σ₁, hi]
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val, q 0 (by omega), q 2 (by omega),
      q 3 (by omega), q 4 (by omega), q 5 (by omega), h0, h2, h3, h4, h5,
      show σ₁ 8 = m by simp [σ₁], stateBitProg_eval _ hτ, Prog.run_ite, Function.update_self]
    set σ₂ := Function.update σ₁ 9 (stateBit D m a l τ s).toNat
    by_cases hb : stateBit D m a l τ s = true
    · simp only [hb, Bool.toNat_true, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
        Prog.run_set, Expr.val]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h0, h1, h2, h3, h4, h5, h7, σ₂, σ₁]
    · have hb' : stateBit D m a l τ s = false := by simpa using hb
      simp only [hb', Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, Prog.run_set, Expr.val,
        Bool.false_eq_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h0, h1, h2, h3, h4, h5, h6, σ₂, σ₁]
  · simp only [hp, ↓reduceIte, ne_eq, not_true_eq_false, Prog.run]
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem labelProg_eval {τ : ℕ} (hτ : τ < (runsMasks a l).length) (s : ℕ) :
    labelProg.eval [D, R, a, l, τ, s] = labelVal D R a l τ s := by
  set σ := Store.ofList [D, R, a, l, τ, s]
  set σ₂ := Function.update (Function.update σ 6 0) 7 R
  have inv0 : BsInv D R a l τ s (0, R) σ₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [σ₂, σ, Store.ofList]
  have hinv : ∀ j, BsInv D R a l τ s ((bsStep fun t ↦ stateBit D t a l τ s)^[j] (0, R))
      ((fun σ ↦ (bsBody.run σ).1)^[j] σ₂) := by
    intro j
    induction j with
    | zero => exact inv0
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact bsBody_step hτ ih
  simp only [Prog.eval, labelProg, Prog.run_seq, Prog.run_set, Expr.val, Prog.run_loop]
  rw [show (Function.update (Function.update σ 6 0) 7 (Function.update σ 6 0 1)) = σ₂ from rfl,
    show σ₂ 1 = R from rfl, Prog.iter_fst _ (fun σ ↦ (bsBody.run σ).1) (fun _ ↦ rfl)]
  obtain ⟨-, h1, -, -, -, -, h6, -⟩ := hinv R.size
  simp only [Prog.run_ite, Expr.val, h1, h6]
  unfold labelVal
  by_cases hl : ((bsStep fun t ↦ stateBit D t a l τ s)^[R.size] (0, R)).1 < R
  · simp [hl, Prog.run, Expr.val, h6]
  · simp [hl, Prog.run, Expr.val]

/-! **The partner and the depth** -/

/-- `mergerPartnerVal D R a l w τ` from inputs `D, R, a, l, N, w, τ` with `N = 2^(a + l)`.
    Registers: `7 = u` (the slot holding `w`), `8` the slot across, encoded. -/
def mergerPartnerProg : Prog :=
  .ite (.lt (.reg 6) (.sub (triE (.add (.reg 2) (.reg 3))) (triE (.reg 2))))
    (.seq (.call posValProg [.reg 0, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6] 7)
    (.seq (.call bitonicPartnerProg [.reg 4, .reg 7, .add (triE (.reg 2)) (.reg 6)] 8)
      (.call labelProg [.reg 0, .reg 1, .reg 2, .reg 3, .reg 6, .sub (.reg 8) (.lit 1)] 0)))
    (.set 0 (.lit 0))

theorem mergerPartnerProg_eval {N w τ : ℕ} (hD : D ≤ 2 ^ l) (hR : R ≤ D * 2 ^ a) (hw : w < R)
    (hN : N = 2 ^ (a + l)) :
    mergerPartnerProg.eval [D, R, a, l, N, w, τ] = mergerPartnerVal D R a l w τ := by
  unfold mergerPartnerVal
  simp only [Prog.eval, mergerPartnerProg, Prog.run_ite, Expr.val, triE_val]
  set σ := Store.ofList [D, R, a, l, N, w, τ]
  simp only [show σ 6 = τ from rfl, show σ 2 = a from rfl, show σ 3 = l from rfl]
  by_cases hτ : τ < tri (a + l) - tri a
  · have hτ' : τ < (runsMasks a l).length := by rw [length_runsMasks]; exact hτ
    simp only [hτ, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, Prog.run_seq]
    set u := posVal D a l w τ
    set σ₁ := Function.update σ 7 u
    set σ₂ := Function.update σ₁ 8 (bitonicPartnerVal (a + l) u (tri a + τ))
    have e1 : ((Prog.call posValProg [.reg 0, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6] 7).run σ).1
        = σ₁ := by
      rw [Prog.run_call']
      simp only [List.map_cons, List.map_nil, Expr.val]
      rw [show σ 0 = D from rfl, show σ 2 = a from rfl, show σ 3 = l from rfl,
        show σ 4 = N from rfl, show σ 5 = w from rfl, show σ 6 = τ from rfl,
        posValProg_eval hD hR hw hN hτ'.le]
    have e2 : ((Prog.call bitonicPartnerProg [.reg 4, .reg 7, .add (triE (.reg 2)) (.reg 6)] 8).run
        σ₁).1 = σ₂ := by
      rw [Prog.run_call']
      simp only [List.map_cons, List.map_nil, Expr.val, triE_val]
      rw [show σ₁ 4 = N from rfl, show σ₁ 7 = u by simp [σ₁], show σ₁ 2 = a from rfl,
        show σ₁ 6 = τ from rfl, bitonicPartnerProg_eval, hN, size_two_pow_sub_one]
    rw [e1, e2, Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val, Function.update_self]
    rw [show σ₂ 0 = D from rfl, show σ₂ 1 = R from rfl, show σ₂ 2 = a from rfl,
      show σ₂ 3 = l from rfl, show σ₂ 6 = τ from rfl,
      show σ₂ 8 = bitonicPartnerVal (a + l) u (tri a + τ) by simp [σ₂], labelProg_eval hτ']
  · simp [hτ, Prog.run, Expr.val]

/-- The number of layers, `tri (a + l) - tri a`, from inputs `D, R, a, l, N`. -/
def mergerDepthProg : Prog := .set 0 (.sub (triE (.add (.reg 2) (.reg 3))) (triE (.reg 2)))

theorem mergerLayered_length (D R a l : ℕ) :
    (mergerLayered D R a l).layers.length = tri (a + l) - tri a := by
  have h : ∀ (Ls : List (Layer (2 ^ (a + l)))) (g : Fin (2 ^ (a + l)) → Fin (R + 2 ^ (a + l)))
      (hg : Function.Injective g), (placeLayers Ls g hg).length = Ls.length := by
    intro Ls
    induction Ls with
    | nil => intros; rfl
    | cons L Ls ih => intro g hg; simp [placeLayers, ih]
  simp [mergerLayered, Layered.restrict, Layered.place, h, runsLayered, length_runsMasks]

theorem mergerDepthProg_eval (D R a l N : ℕ) :
    mergerDepthProg.eval [D, R, a, l, N] = (mergerLayered D R a l).layers.length := by
  rw [mergerLayered_length]; rfl

end Uniform

end
