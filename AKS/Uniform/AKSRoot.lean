module
/-
  # Capped Powers and Integer Roots

  `capPowProg`: `min(c^b, M)` for inputs `c, b, M` (`M ≥ 1`), multiplying `b` times and capping
  at `M`, so values stay below `M · c`. `rootProg`: `⌊n^{1/b}⌋` for inputs `n, b` (`b ≥ 1`), by
  binary search on the `size n + 1` bits, testing `(y + t)^b ≤ n` with a capped power.
  Each comes with its value (`capPowProg_eval`, `rootProg_spec`) and a `Fuel` bound.
-/

public import AKS.Uniform.Fuel

@[expose] public section

namespace Uniform

open Prog

/-! **Capped powers** -/

/-- One pass: `z := min(z c, M)`, written `z c − (z c − M)`. -/
def capBody : Prog :=
  .set 3 (.sub (.mul (.reg 3) (.reg 0)) (.sub (.mul (.reg 3) (.reg 0)) (.reg 2)))

/-- `min(c^b, M)` for inputs `c, b, M`, `M ≥ 1`. -/
def capPowProg : Prog :=
  .seq (.set 3 (.lit 1)) (.seq (.loop (.reg 1) capBody) (.set 0 (.reg 3)))

theorem sub_sub_min (a b : ℕ) : a - (a - b) = min a b := by omega

def capStep (σ : Store) : Store := Function.update σ 3 (min (σ 3 * σ 0) (σ 2))

theorem capStep_body (σ : Store) : (capBody.run σ).1 = capStep σ := by
  simp only [capBody, run_set, capStep, Expr.val, sub_sub_min]

theorem min_pow_step (c j M : ℕ) :
    min (min (c ^ j) M * c) M = min (c ^ (j + 1)) M := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  rw [pow_succ]
  by_cases h : c ^ j ≤ M
  · rw [min_eq_left h]
  · have e1 : min (c ^ j) M = M := min_eq_right (by omega)
    have e2 : M ≤ c ^ j * c := le_trans (by omega) (Nat.le_mul_of_pos_right (c ^ j) hc)
    rw [e1, min_eq_right (Nat.le_mul_of_pos_right M hc), min_eq_right e2]

theorem capStep_iter (σ : Store) (h3 : σ 3 = 1) (h2 : 1 ≤ σ 2) : ∀ j,
    (∀ i, i ≠ 3 → (capStep^[j] σ) i = σ i) ∧ (capStep^[j] σ) 3 = min (σ 0 ^ j) (σ 2)
  | 0 => ⟨fun _ _ ↦ rfl, by simp [h3]; omega⟩
  | j + 1 => by
    obtain ⟨hne, h⟩ := capStep_iter σ h3 h2 j
    rw [Function.iterate_succ_apply']
    refine ⟨fun i hi ↦ by rw [capStep, Function.update_of_ne hi, hne i hi], ?_⟩
    rw [capStep, Function.update_self, h, hne 0 (by omega), hne 2 (by omega),
      min_pow_step _ _ _]

/-- The store after the first assignment. -/
theorem capPow_iter (c b M : ℕ) (hM : 1 ≤ M) (j : ℕ) :
    let σ := Function.update (Store.ofList [c, b, M]) 3 1
    (∀ i, i ≠ 3 → (capStep^[j] σ) i = σ i) ∧ (capStep^[j] σ) 3 = min (c ^ j) M :=
  capStep_iter _ (by simp) (by simp [Store.ofList]; omega) j

theorem capPowProg_eval {c b M : ℕ} (hM : 1 ≤ M) : capPowProg.eval [c, b, M] = min (c ^ b) M := by
  simp only [Prog.eval, capPowProg, run_seq, run_set, run_loop, iter_fst _ capStep capStep_body,
    Function.update_self, Expr.val]
  have := (capPow_iter c b M hM b).2
  simpa [Store.ofList] using this

theorem capPowProg_fuel {K S c b M : ℕ} (hM : 1 ≤ M) (hb : b ≤ K) (hMS : M < 2 ^ S) :
    Fuel K S capPowProg (Store.ofList [c, b, M]) := by
  have h1 : 1 < 2 ^ S := lt_of_le_of_lt hM hMS
  refine fuel_seq (fuel_set (by simpa [Expr.val] using h1)) (fuel_seq ?_ (fuel_set ?_))
  · refine fuel_loop' capStep capStep_body (by simpa [Expr.val, Store.ofList] using hb) ?_
    intro j _
    obtain ⟨hne, h3⟩ := capPow_iter c b M hM j
    simp only [run_set] at hne h3 ⊢
    show Expr.val _ (.sub (.mul (.reg 3) (.reg 0)) (.sub (.mul (.reg 3) (.reg 0)) (.reg 2))) < _
    simp only [Expr.val, sub_sub_min]
    rw [hne 2 (by omega)]
    simp only [Function.update_apply, Store.ofList]
    simp only [show (2 : ℕ) ≠ 3 by omega, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]
    exact lt_of_le_of_lt (min_le_right _ _) hMS
  · show ((loop (.reg 1) capBody).run _).1 3 < 2 ^ S
    rw [run_loop, iter_fst _ capStep capStep_body]
    have := (capPow_iter c b M hM b).2
    simp only [run_set] at this ⊢
    simp only [Expr.val, Function.update_apply, Store.ofList] at this ⊢
    simp only [show (1 : ℕ) ≠ 3 by omega, ↓reduceIte, List.getD_cons_succ,
      List.getD_cons_zero] at this ⊢
    rw [this]; exact lt_of_le_of_lt (min_le_right _ _) hMS

/-! **Integer roots** -/

/-- One binary-search pass: `cap := min((y + t)^b, n + 1)`; `y := y + t` if `cap ≤ n`;
    `t := t / 2`. Registers: `0 = n`, `1 = b`, `2 = y`, `3 = t`, `4 = cap`. -/
def rootBody : Prog :=
  .seq (.call capPowProg [.add (.reg 2) (.reg 3), .reg 1, .add (.reg 0) (.lit 1)] 4)
  (.seq (.set 2 (.add (.reg 2) (.mul (.reg 3) (.sub (.lit 1) (.lt (.reg 0) (.reg 4))))))
  (.set 3 (.div (.reg 3) (.lit 2))))

/-- Doubling `t`. -/
def dblBody : Prog := .set 3 (.add (.reg 3) (.reg 3))

/-- `⌊n^{1/b}⌋` for inputs `n, b`, `b ≥ 1`. -/
def rootProg : Prog :=
  .seq (.set 3 (.lit 1))
  (.seq (.loop (.size (.reg 0)) dblBody)
  (.seq (.set 2 (.lit 0))
  (.seq (.loop (.add (.size (.reg 0)) (.lit 1)) rootBody)
  (.set 0 (.reg 2)))))

def dblStep (σ : Store) : Store := Function.update σ 3 (σ 3 + σ 3)

theorem dblStep_body (σ : Store) : (dblBody.run σ).1 = dblStep σ := rfl

theorem dblStep_iter (σ : Store) : ∀ j,
    (∀ i, i ≠ 3 → (dblStep^[j] σ) i = σ i) ∧ (dblStep^[j] σ) 3 = σ 3 * 2 ^ j
  | 0 => ⟨fun _ _ ↦ rfl, by simp⟩
  | j + 1 => by
    obtain ⟨hne, h⟩ := dblStep_iter σ j
    rw [Function.iterate_succ_apply']
    refine ⟨fun i hi ↦ by rw [dblStep, Function.update_of_ne hi, hne i hi], ?_⟩
    rw [dblStep, Function.update_self, h, pow_succ]; ring

/-- The root step on stores, with the capped power evaluated. -/
def rootStep (σ : Store) : Store :=
  let σ₁ := Function.update σ 4 (capPowProg.eval [σ 2 + σ 3, σ 1, σ 0 + 1])
  let σ₂ := Function.update σ₁ 2 (σ₁ 2 + σ₁ 3 * (1 - if σ₁ 0 < σ₁ 4 then 1 else 0))
  Function.update σ₂ 3 (σ₂ 3 / 2)

theorem rootStep_body (σ : Store) : (rootBody.run σ).1 = rootStep σ := rfl

theorem rootStep_regs (σ : Store) :
    rootStep σ 0 = σ 0 ∧ rootStep σ 1 = σ 1 ∧ rootStep σ 3 = σ 3 / 2 ∧
      rootStep σ 2 = if (σ 2 + σ 3) ^ σ 1 ≤ σ 0 then σ 2 + σ 3 else σ 2 := by
  have hc := capPowProg_eval (c := σ 2 + σ 3) (b := σ 1) (M := σ 0 + 1) (by omega)
  simp only [rootStep, Function.update_apply]
  simp only [show (0 : ℕ) ≠ 3 by omega, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 4 by omega,
    show (1 : ℕ) ≠ 3 by omega, show (1 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 4 by omega,
    show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ 4 by omega, show (2 : ℕ) ≠ 3 by omega,
    show (2 : ℕ) ≠ 4 by omega, ↓reduceIte, hc, true_and]
  by_cases h : (σ 2 + σ 3) ^ σ 1 ≤ σ 0
  · have h' : ¬σ 0 < min ((σ 2 + σ 3) ^ σ 1) (σ 0 + 1) := by rw [min_eq_left (by omega)]; omega
    simp only [h, h', ↓reduceIte]; omega
  · have h' : σ 0 < min ((σ 2 + σ 3) ^ σ 1) (σ 0 + 1) := by rw [lt_min_iff]; omega
    simp only [h, h', ↓reduceIte]; omega

/-- The search invariant after `j ≤ size n + 1` passes. -/
def RootInv (n b j : ℕ) (σ : Store) : Prop :=
  σ 0 = n ∧ σ 1 = b ∧ σ 3 = 2 ^ (n.size + 1 - j) / 2 ∧ σ 2 ^ b ≤ n ∧
    n < (σ 2 + 2 ^ (n.size + 1 - j)) ^ b

theorem rootInv_step {n b j : ℕ} (hj : j ≤ n.size) {σ : Store} (h : RootInv n b j σ) :
    RootInv n b (j + 1) (rootStep σ) := by
  obtain ⟨h0, h1, h3, hlo, hhi⟩ := h
  obtain ⟨r0, r1, r3, r2⟩ := rootStep_regs σ
  have hu : 2 ^ (n.size + 1 - j) = 2 * 2 ^ (n.size - j) := by
    rw [show n.size + 1 - j = n.size - j + 1 by omega, pow_succ]; ring
  have ht : σ 3 = 2 ^ (n.size - j) := by rw [h3, hu]; simp
  have he : n.size + 1 - (j + 1) = n.size - j := by omega
  refine ⟨by rw [r0, h0], by rw [r1, h1], by rw [r3, ht, he], ?_⟩
  rw [r2, he, h0, h1, ht]
  rw [h0, h1, ht] at *
  rw [hu] at hhi
  split
  · exact ⟨by assumption, by rw [show σ 2 + 2 ^ (n.size - j) + 2 ^ (n.size - j) =
      σ 2 + 2 * 2 ^ (n.size - j) by ring]; exact hhi⟩
  · exact ⟨hlo, by omega⟩

/-- The store before the search loop. -/
def rootStart (n b : ℕ) : Store :=
  Function.update (dblStep^[n.size] (Function.update (Store.ofList [n, b]) 3 1)) 2 0

theorem rootStart_inv {n b : ℕ} (hb : 1 ≤ b) : RootInv n b 0 (rootStart n b) := by
  obtain ⟨hne, h3⟩ := dblStep_iter (Function.update (Store.ofList [n, b]) 3 1) n.size
  simp only [Function.update_self, one_mul] at h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [rootStart, hne 0 (by omega), Store.ofList]
  · simp [rootStart, hne 1 (by omega), Store.ofList]
  · simp only [rootStart, Function.update_of_ne (show (3 : ℕ) ≠ 2 by omega), h3, Nat.sub_zero,
      pow_succ, Nat.mul_div_cancel _ (show 0 < 2 by omega)]
  · simp [rootStart, Nat.zero_pow (show 0 < b by omega)]
  · simp only [rootStart, Function.update_self, zero_add, Nat.sub_zero]
    have h1 : n < 2 ^ (n.size + 1) :=
      lt_trans (Nat.lt_size_self n) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    exact lt_of_lt_of_le h1 (Nat.le_self_pow (by omega) _)

theorem rootInv_iter {n b : ℕ} (hb : 1 ≤ b) : ∀ j, j ≤ n.size + 1 →
    RootInv n b j (rootStep^[j] (rootStart n b))
  | 0, _ => rootStart_inv hb
  | j + 1, hj => by
    rw [Function.iterate_succ_apply']
    exact rootInv_step (by omega) (rootInv_iter hb j (by omega))

/-- The integer `b`-th root. -/
def iroot (n b : ℕ) : ℕ := rootProg.eval [n, b]

theorem rootProg_run (n b : ℕ) :
    (rootProg.run (Store.ofList [n, b])).1 0 = (rootStep^[n.size + 1] (rootStart n b)) 2 := by
  simp only [rootProg, run_seq, run_set, run_loop, iter_fst _ dblStep dblStep_body,
    iter_fst _ rootStep rootStep_body, Function.update_self, Expr.val]
  have e0 : (Function.update (Store.ofList [n, b]) 3 1) 0 = n := by simp [Store.ofList]
  rw [e0]
  have e1 : (Function.update (dblStep^[n.size] (Function.update (Store.ofList [n, b]) 3 1)) 2 0) 0
      = n := by
    rw [Function.update_of_ne (by omega), (dblStep_iter _ _).1 0 (by omega), e0]
  rw [e1]; rfl

/-- `iroot n b` is the integer root: `y^b ≤ n < (y + 1)^b`. -/
theorem iroot_spec {n b : ℕ} (hb : 1 ≤ b) : iroot n b ^ b ≤ n ∧ n < (iroot n b + 1) ^ b := by
  have h := rootInv_iter hb (n.size + 1) le_rfl
  unfold iroot Prog.eval
  rw [rootProg_run]
  have h4 := h.2.2.2.2
  rw [Nat.sub_self, pow_zero] at h4
  exact ⟨h.2.2.2.1, h4⟩

theorem iroot_eq {n b m : ℕ} (hb : 1 ≤ b) (h : m ^ b = n) : iroot n b = m := by
  obtain ⟨h1, h2⟩ := iroot_spec (n := n) hb
  have hb0 : b ≠ 0 := by omega
  have e1 : iroot n b ≤ m := (Nat.pow_le_pow_iff_left hb0).mp (h1.trans_eq h.symm)
  have e2 : m < iroot n b + 1 := (Nat.pow_lt_pow_iff_left hb0).mp (lt_of_eq_of_lt h h2)
  omega

/-! **Fuel of the root search** -/

theorem fuel_set_of {K S i : ℕ} {e : Expr} {σ : Store} (h : e.val σ < 2 ^ S) :
    Fuel K S (.set i e) σ := h

theorem rootBody_fuel {K S n b j : ℕ} (hb : b ≤ n.size) (hK : n.size ≤ K) (hS : n.size + 1 < S)
    (hj : j ≤ n.size) {σ : Store} (h : RootInv n b j σ) (hb1 : 1 ≤ b) : Fuel K S rootBody σ := by
  obtain ⟨h0, h1, h3, hlo, -⟩ := h
  have hs : 2 ^ n.size < 2 ^ S := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hs1 : 2 ^ (n.size + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at hs1
  have hn := Nat.lt_size_self n
  have hbs : b < 2 ^ n.size := lt_of_le_of_lt hb (Nat.lt_two_pow_self)
  have hu : 2 ^ (n.size + 1 - j) = 2 * 2 ^ (n.size - j) := by
    rw [show n.size + 1 - j = n.size - j + 1 by omega, pow_succ]; ring
  have ht : σ 3 ≤ 2 ^ n.size := by
    rw [h3, hu, Nat.mul_div_cancel_left _ (by omega)]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hy : σ 2 ≤ n := le_trans (Nat.le_self_pow (by omega) _) hlo
  have hc := capPowProg_eval (c := σ 2 + σ 3) (b := b) (M := n + 1) (by omega)
  refine fuel_seq (fuel_call ?_ ?_) (fuel_seq (fuel_set_of ?_) (fuel_set_of ?_))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [Expr.val] <;> omega
  · simp only [List.map_cons, List.map_nil, Expr.val]
    exact capPowProg_fuel (by omega) (by rw [h1]; omega) (by omega)
  · simp only [run_call', List.map_cons, List.map_nil, Expr.val, Function.update_apply,
      show (2 : ℕ) ≠ 4 by omega, show (3 : ℕ) ≠ 4 by omega, show (0 : ℕ) ≠ 4 by omega,
      ↓reduceIte, h0, h1, hc]
    split
    · omega
    · rename_i hlt
      have h2 := not_lt.mp hlt
      rw [min_le_iff] at h2
      have : (σ 2 + σ 3) ^ b ≤ n := by omega
      have : σ 2 + σ 3 ≤ n := le_trans (Nat.le_self_pow (by omega) _) this
      omega
  · simp only [run_set, run_call', List.map_cons, List.map_nil, Expr.val, Function.update_apply,
      show (3 : ℕ) ≠ 4 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

theorem rootProg_fuel {K S n b : ℕ} (hb1 : 1 ≤ b) (hb : b ≤ n.size) (hK : n.size + 1 ≤ K)
    (hS : n.size + 1 < S) : Fuel K S rootProg (Store.ofList [n, b]) := by
  have hs : 2 ^ n.size < 2 ^ S := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hn := Nat.lt_size_self n
  have h1S : 1 < 2 ^ S := lt_of_le_of_lt (Nat.one_le_two_pow) hs
  have e0 : Function.update (Store.ofList [n, b]) 3 1 0 = n := by simp [Store.ofList]
  have e1 : Function.update (dblStep^[n.size] (Function.update (Store.ofList [n, b]) 3 1)) 2 0 0
      = n := by
    rw [Function.update_of_ne (by omega), (dblStep_iter _ _).1 0 (by omega), e0]
  refine fuel_seq (fuel_set_of (by simpa [Expr.val] using h1S)) (fuel_seq ?_ ?_)
  · refine fuel_loop' dblStep dblStep_body (by simp only [run_set, Expr.val]; rw [e0]; omega) ?_
    intro j hj
    simp only [run_set, Expr.val] at hj
    rw [e0] at hj
    obtain ⟨-, h3⟩ := dblStep_iter (Function.update (Store.ofList [n, b]) 3 1) j
    simp only [Function.update_self, one_mul] at h3
    show Expr.val _ (.add (.reg 3) (.reg 3)) < 2 ^ S
    simp only [Expr.val, run_set, h3]
    have : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hj) hs
  · have eA : ((loop (.size (.reg 0)) dblBody).run ((Prog.set 3 (.lit 1)).run
        (Store.ofList [n, b])).1).1 =
          dblStep^[n.size] (Function.update (Store.ofList [n, b]) 3 1) := by
      rw [run_loop, iter_fst _ dblStep dblStep_body]
      simp only [run_set, Expr.val]; rw [e0]
    rw [eA]
    refine fuel_seq (fuel_set_of (by simp only [Expr.val]; omega)) (fuel_seq ?_ ?_)
    · refine fuel_loop' rootStep rootStep_body (by simp only [run_set, Expr.val]; rw [e1]; omega) ?_
      intro j hj
      simp only [run_set, Expr.val] at hj
      rw [e1] at hj
      exact rootBody_fuel hb (by omega) hS (by omega) (rootInv_iter hb1 j (by omega)) hb1
    · show ((loop (.add (.size (.reg 0)) (.lit 1)) rootBody).run (rootStart n b)).1 2 < 2 ^ S
      rw [run_loop, iter_fst _ rootStep rootStep_body]
      simp only [Expr.val]
      rw [show rootStart n b 0 = n from e1]
      have h := (rootInv_iter hb1 (n.size + 1) le_rfl).2.2.2.1
      have : (rootStep^[n.size + 1] (rootStart n b)) 2 ≤ n :=
        le_trans (Nat.le_self_pow (by omega) _) h
      omega

end Uniform

end
