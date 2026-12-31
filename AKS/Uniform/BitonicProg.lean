module
/-
  # The Bitonic Partner Program

  `stageProg` computes `stage k τ` with one pass per stage. `bitonicPartnerProg` computes
  `bitonicPartnerVal (clog 2 n) w τ` from `n, w, τ`, calling `stageProg` and `pow2Prog`.
-/

public import AKS.Uniform.BitonicMath
public import AKS.Uniform.Lib

@[expose] public section

namespace Uniform

/-! **Finding the stage** -/

/-- One pass: `j ← j + 1`, `T ← T + j` (so `T = tri j`), and `g ← j` when `T ≤ τ`.
    Registers: `0 = k`, `1 = τ`, `2 = j`, `3 = T`, `4 = g`. -/
def stageBody : Prog :=
  .seq (.set 2 (.add (.reg 2) (.lit 1)))
    (.seq (.set 3 (.add (.reg 3) (.reg 2)))
      (.ite (.lt (.reg 1) (.reg 3)) .skip (.set 4 (.reg 2))))

/-- `stage k τ` for inputs `k, τ`. -/
def stageProg : Prog := .seq (.loop (.reg 0) stageBody) (.set 0 (.reg 4))

/-- The store after `j` passes. -/
theorem stageBody_iter (k τ : ℕ) : ∀ j,
    let t := (fun s ↦ (stageBody.run s).1)^[j] (Store.ofList [k, τ])
    t 1 = τ ∧ t 2 = j ∧ t 3 = tri j ∧ t 4 = Nat.findGreatest (fun i ↦ tri i ≤ τ) j
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | j + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := stageBody_iter k τ j
    simp only [Function.iterate_succ_apply']
    set t := (fun s ↦ (stageBody.run s).1)^[j] (Store.ofList [k, τ])
    simp only [stageBody, Prog.run_seq, Prog.run_set, Prog.run_ite, Expr.val,
      Function.update_apply, h1, h2, h3, Nat.findGreatest_succ, tri_succ]
    by_cases hτ : τ < tri j + (j + 1)
    · simp [hτ, Prog.run, h1, h4, Nat.not_le.mpr hτ]
    · simp [hτ, h1, Nat.le_of_not_lt hτ]

theorem stageProg_eval (k τ : ℕ) : stageProg.eval [k, τ] = stage k τ := by
  have h := (stageBody_iter k τ k).2.2.2
  simp only [Prog.eval, stageProg, Prog.run_seq, Prog.run_set, Prog.run_loop,
    Prog.iter_fst _ _ (fun _ ↦ rfl), Expr.val, Function.update_self]
  exact h

/-- One pass costs at most `14 (S + 1)^2` while `j < k` and `τ`, `tri k` are below `2^S`. -/
theorem stageBody_cost {k τ S j : ℕ} (hj : j < k) (hτ : τ < 2 ^ S) (hk : tri k < 2 ^ S)
    (hk' : k < 2 ^ S) (t : Store) (h1 : t 1 = τ) (h2 : t 2 = j) (h3 : t 3 = tri j) :
    (stageBody.run t).2 ≤ 14 * (S + 1) ^ 2 := by
  have hS : 1 < 2 ^ S := by omega
  have htj : tri (j + 1) ≤ tri k := tri_mono (by omega)
  rw [tri_succ] at htj
  have cr : ∀ (s : Store) i, Expr.cost s (Expr.reg i) = 1 := fun _ _ ↦ rfl
  simp only [stageBody, Prog.run_seq, Prog.run_set, Prog.run_ite]
  have c1 := Expr.cost_le t S (.add (.reg 2) (.lit 1))
    ⟨by simp only [Expr.val]; omega, by simp only [Expr.val]; omega, trivial,
      by simp only [Expr.Small]; omega⟩
  set t₂ := Function.update t 2 ((Expr.add (.reg 2) (.lit 1)).val t)
  have v₂ : t₂ 2 = j + 1 := by simp [t₂, Expr.val, h2]
  have v₃ : t₂ 3 = tri j := by simp [t₂, h3]
  have c2 := Expr.cost_le t₂ S (.add (.reg 3) (.reg 2))
    ⟨by simp only [Expr.val]; omega, by simp only [Expr.val]; omega, trivial, trivial⟩
  set t₃ := Function.update t₂ 3 ((Expr.add (.reg 3) (.reg 2)).val t₂)
  have w₁ : t₃ 1 = τ := by simp [t₃, t₂, h1]
  have w₃ : t₃ 3 = tri j + (j + 1) := by simp [t₃, Expr.val, v₃, v₂]
  have c3 := Expr.cost_le t₃ S (.lt (.reg 1) (.reg 3))
    ⟨by simp only [Expr.val]; omega, by simp only [Expr.val]; omega, trivial, trivial⟩
  have hp : 0 < (S + 1) ^ 2 := by positivity
  simp only [Expr.nodes] at c1 c2 c3
  split <;> simp only [Prog.run, cr] <;> omega

theorem stageProg_cost {k τ S : ℕ} (hτ : τ < 2 ^ S) (hk : tri k < 2 ^ S) (hk' : k < 2 ^ S) :
    stageProg.cost [k, τ] ≤ (k + 1) * (14 * (S + 1) ^ 2 + 1) + 4 := by
  have hl := Prog.iter_cost_le_of _ (fun s ↦ (stageBody.run s).1) (fun _ ↦ rfl)
    (14 * (S + 1) ^ 2) k (Store.ofList [k, τ]) fun j hj ↦ by
      obtain ⟨h1, h2, h3, _⟩ := stageBody_iter k τ j
      exact stageBody_cost hj hτ hk hk' _ h1 h2 h3
  simp only [Prog.cost, stageProg, Prog.run_seq, Prog.run_set, Prog.run_loop, Expr.cost]
  have h0 : Expr.val (Store.ofList [k, τ]) (Expr.reg 0) = k := rfl
  rw [h0]
  nlinarith

/-! **The partner program** -/

theorem clog_two_eq_size (n : ℕ) : Nat.clog 2 n = (n - 1).size := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have := Nat.lt_size_self (n - 1)
    omega
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) n
    have : 0 < 2 ^ Nat.clog 2 n := by positivity
    omega

/-- `w / p * p + (p - 1 - w % p) + 1`: the cross partner, encoded. -/
def crossExpr : Expr :=
  .add (.add (.mul (.div (.reg 1) (.reg 6)) (.reg 6)) (.sub (.sub (.reg 6) (.lit 1)) (.mod (.reg 1) (.reg 6))))
    (.lit 1)

/-- The cross layer: `p = 2^(g+1)`, then the reflected wire. -/
def bpCross : Prog := .seq (.call pow2Prog [.add (.reg 4) (.lit 1)] 6) (.set 0 crossExpr)

/-- A compare layer: `p = 2^(g-r)`, then flip bit `g - r`. -/
def bpCompare : Prog :=
  .seq (.call pow2Prog [.sub (.reg 4) (.reg 5)] 6)
    (.ite (.lt (.mod (.reg 1) (.add (.reg 6) (.reg 6))) (.reg 6))
      (.set 0 (.add (.add (.reg 1) (.reg 6)) (.lit 1)))
      (.set 0 (.add (.sub (.reg 1) (.reg 6)) (.lit 1))))

/-- `r = τ - tri g`, then the cross or a compare layer. -/
def bpRest : Prog :=
  .seq (.set 5 (.sub (.reg 2) (.div (.mul (.reg 4) (.add (.reg 4) (.lit 1))) (.lit 2))))
    (.ite (.eq (.reg 5) (.lit 0)) bpCross bpCompare)

/-- Partner of wire `w` at layer `τ` of bitonic sort on `2^(clog 2 n)` wires, from inputs
    `n, w, τ`. Registers: `3 = k`, `4 = g` (the stage), `5 = r` (the layer in the stage),
    `6 = p` (a power of two). -/
def bitonicPartnerProg : Prog :=
  .seq (.set 3 (.size (.sub (.reg 0) (.lit 1))))
  (.seq (.call stageProg [.reg 3, .reg 2] 4)
  (.ite (.eq (.reg 4) (.reg 3)) (.set 0 (.lit 0)) bpRest))

theorem bitonicPartnerProg_eval (n w τ : ℕ) :
    bitonicPartnerProg.eval [n, w, τ] = bitonicPartnerVal (n - 1).size w τ := by
  set k := (n - 1).size
  set g := stage k τ
  set s₀ := Store.ofList [n, w, τ]
  set s₁ := Function.update s₀ 3 k
  set s₂ := Function.update s₁ 4 g
  have e1 : ((Prog.set 3 (.size (.sub (.reg 0) (.lit 1)))).run s₀).1 = s₁ := rfl
  have e2 : ((Prog.call stageProg [.reg 3, .reg 2] 4).run s₁).1 = s₂ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val]
    rw [show s₁ 3 = k by simp [s₁], show s₁ 2 = τ by simp [s₁, s₀, Store.ofList], stageProg_eval]
  show ((bitonicPartnerProg.run s₀).1 0) = _
  simp only [bitonicPartnerProg, bpRest, bpCross, bpCompare, Prog.run_seq, e1, e2, Prog.run_ite]
  have v4 : s₂ 4 = g := by simp [s₂]
  have v3 : s₂ 3 = k := by simp [s₂, s₁]
  have v2 : s₂ 2 = τ := by simp [s₂, s₁, s₀, Store.ofList]
  have v1 : s₂ 1 = w := by simp [s₂, s₁, s₀, Store.ofList]
  unfold bitonicPartnerVal
  rw [show stage k τ = g from rfl]
  by_cases hgk : g = k
  · simp [Expr.val, v4, v3, hgk, Prog.run]
  · simp only [Expr.val, v4, v3, hgk, ne_eq, not_true_eq_false, ↓reduceIte, Prog.run_set]
    set r := τ - tri g
    have e3 : s₂ 2 - g * (g + 1) / 2 = r := by rw [v2]; rfl
    rw [e3]
    set s₃ := Function.update s₂ 5 r
    have u5 : s₃ 5 = r := by simp [s₃]
    have u4 : s₃ 4 = g := by simp [s₃, v4]
    have u1 : s₃ 1 = w := by simp [s₃, v1]
    by_cases hr : r = 0
    · simp only [Expr.val, u5, hr, ↓reduceIte, one_ne_zero, not_false_eq_true,
        Prog.run_call', List.map_cons, List.map_nil, u4, pow2Prog_eval, Function.update_self]
      simp [crossExpr, Expr.val, u1]
    · simp only [Expr.val, u5, hr, ↓reduceIte, not_true_eq_false,
        Prog.run_call', List.map_cons, List.map_nil, u4, pow2Prog_eval]
      simp only [Function.update_self, Function.update_apply, u1, show (1 : ℕ) ≠ 6 by omega,
        ite_false]
      split_ifs <;> simp_all

/-! **Cost** -/

theorem cost_reg (s : Store) (i : ℕ) : Expr.cost s (.reg i) = 1 := rfl

theorem ite_snd_le_max (c : Prop) [Decidable c] (a b : Store × ℕ) :
    (if c then a else b).2 ≤ max a.2 b.2 := by
  split <;> simp

theorem bpCross_cost {S w g : ℕ} (t : Store) (h1 : t 1 = w) (h4 : t 4 = g)
    (hw : w + 2 ^ (g + 2) < 2 ^ S) : (bpCross.run t).2 ≤ 8 * (g + 4) ^ 3 + 18 * (S + 1) ^ 2 + 2 := by
  have hp : 2 ^ (g + 2) = 2 * 2 ^ (g + 1) := by ring
  have hg : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have ha := Expr.cost_le t S (.add (.reg 4) (.lit 1))
    ⟨by simp only [Expr.val, h4]; omega, by simp only [Expr.val]; omega, trivial,
      by simp only [Expr.Small]; omega⟩
  simp only [Expr.nodes] at ha
  have hP := pow2Prog_cost (g + 1)
  rw [show g + 1 + 3 = g + 4 by omega] at hP
  simp only [bpCross, Prog.run_seq, Prog.run_set, Prog.run_call', List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Expr.val, h4, pow2Prog_eval]
  set t' := Function.update t 6 (2 ^ (g + 1))
  have u1 : t' 1 = w := by simp [t', h1]
  have u6 : t' 6 = 2 ^ (g + 1) := by simp [t']
  have hd := Nat.div_mul_le_self w (2 ^ (g + 1))
  have hd' := Nat.div_le_self w (2 ^ (g + 1))
  have hm := Nat.mod_lt w (show 0 < 2 ^ (g + 1) by positivity)
  have hc := Expr.cost_le t' S crossExpr (by
    simp only [crossExpr, Expr.Small, Expr.val, u1, u6]
    and_intros <;> first | trivial | omega)
  rw [show crossExpr.nodes = 15 from rfl] at hc
  omega

theorem bpCompare_cost {S w g r : ℕ} (t : Store) (h1 : t 1 = w) (h4 : t 4 = g) (h5 : t 5 = r)
    (hr : r ≤ g) (hw : w + 2 ^ (g + 2) < 2 ^ S) :
    (bpCompare.run t).2 ≤ 8 * (g + 4) ^ 3 + 15 * (S + 1) ^ 2 + 3 := by
  have hgS : g < 2 ^ S := by
    have : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
    omega
  have hpg : 2 ^ (g - r) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpp : 2 ^ (g + 2) = 4 * 2 ^ g := by ring
  have hpos : 0 < 2 ^ (g - r) := by positivity
  have ha := Expr.cost_le t S (.sub (.reg 4) (.reg 5))
    ⟨by simp only [Expr.val, h4]; omega, by simp only [Expr.val, h5]; omega, trivial, trivial⟩
  simp only [Expr.nodes] at ha
  have hP := pow2Prog_cost (g - r)
  have hP' : (g - r + 3) ^ 3 ≤ (g + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  simp only [bpCompare, Prog.run_seq, Prog.run_call', List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Expr.val, h4, h5, pow2Prog_eval, Prog.run_ite]
  set t' := Function.update t 6 (2 ^ (g - r))
  have u1 : t' 1 = w := by simp [t', h1]
  have u6 : t' 6 = 2 ^ (g - r) := by simp [t']
  have hm := Nat.mod_lt w (show 0 < 2 ^ (g - r) + 2 ^ (g - r) by omega)
  have hl := Expr.cost_le t' S (.lt (.mod (.reg 1) (.add (.reg 6) (.reg 6))) (.reg 6)) (by
    simp only [Expr.Small, Expr.val, u1, u6]
    and_intros <;> first | trivial | omega)
  have hu := Expr.cost_le t' S (.add (.add (.reg 1) (.reg 6)) (.lit 1)) (by
    simp only [Expr.Small, Expr.val, u1, u6]
    and_intros <;> first | trivial | omega)
  have hd := Expr.cost_le t' S (.add (.sub (.reg 1) (.reg 6)) (.lit 1)) (by
    simp only [Expr.Small, Expr.val, u1, u6]
    and_intros <;> first | trivial | omega)
  simp only [Expr.nodes] at hl hu hd
  have ra : ((Prog.set 0 (.add (.add (.reg 1) (.reg 6)) (.lit 1))).run t').2 =
      Expr.cost t' (.add (.add (.reg 1) (.reg 6)) (.lit 1)) + 1 := rfl
  have rb : ((Prog.set 0 (.add (.sub (.reg 1) (.reg 6)) (.lit 1))).run t').2 =
      Expr.cost t' (.add (.sub (.reg 1) (.reg 6)) (.lit 1)) + 1 := rfl
  by_cases hc : t' 1 % (t' 6 + t' 6) < t' 6
  · simp only [hc, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, ra]
    omega
  · simp only [hc, ↓reduceIte, ne_eq, not_true_eq_false, rb]
    omega

theorem bpRest_cost {S w τ g : ℕ} (t : Store) (h1 : t 1 = w) (h2 : t 2 = τ) (h4 : t 4 = g)
    (hτ : τ < 2 ^ S) (hgg : g * (g + 1) < 2 ^ S) (h2S : 2 < 2 ^ S) (hlo : tri g ≤ τ)
    (hhi : τ < tri g + (g + 1)) (hw : w + 2 ^ (g + 2) < 2 ^ S) :
    (bpRest.run t).2 ≤ 8 * (g + 4) ^ 3 + 30 * (S + 1) ^ 2 + 5 := by
  have htri : tri g = g * (g + 1) / 2 := rfl
  have hdv := Nat.div_le_self (g * (g + 1)) 2
  have hg1S : g + 1 < 2 ^ S := by
    rcases Nat.eq_zero_or_pos g with h | h
    · omega
    · nlinarith
  have hg1 : g + 1 ≤ g * (g + 1) + 1 := by nlinarith
  have hg2 : g ≤ g * (g + 1) := by nlinarith
  have hr0 := Expr.cost_le t S
    (.sub (.reg 2) (.div (.mul (.reg 4) (.add (.reg 4) (.lit 1))) (.lit 2))) (by
      simp only [Expr.Small, Expr.val, h2, h4]
      and_intros <;> first | trivial | omega)
  simp only [Expr.nodes] at hr0
  simp only [bpRest, Prog.run_seq, Prog.run_set, Prog.run_ite]
  set t' := Function.update t 5
    (Expr.val t (.sub (.reg 2) (.div (.mul (.reg 4) (.add (.reg 4) (.lit 1))) (.lit 2))))
  have u1 : t' 1 = w := by simp [t', h1]
  have u4 : t' 4 = g := by simp [t', h4]
  have u5 : t' 5 = τ - tri g := by simp [t', Expr.val, h2, h4, htri]
  have he := Expr.cost_le t' S (.eq (.reg 5) (.lit 0)) (by
    simp only [Expr.Small, Expr.val, u5]
    and_intros <;> first | trivial | omega)
  simp only [Expr.nodes] at he
  have hc := bpCross_cost t' u1 u4 hw
  have hm := bpCompare_cost t' u1 u4 u5 (by omega) hw
  split <;> omega

theorem bitonicPartnerProg_cost {S n w τ : ℕ} (hn : n < 2 ^ S) (hτ : τ < 2 ^ S)
    (h2S : 2 < 2 ^ S) (hkk : (n - 1).size * ((n - 1).size + 1) < 2 ^ S)
    (hw : w + 2 ^ ((n - 1).size + 1) < 2 ^ S) :
    bitonicPartnerProg.cost [n, w, τ] ≤
      ((n - 1).size + 1) * (14 * (S + 1) ^ 2 + 1) + 8 * ((n - 1).size + 4) ^ 3 +
        40 * (S + 1) ^ 2 + 20 := by
  set k := (n - 1).size
  set g := stage k τ
  set s₀ := Store.ofList [n, w, τ]
  set s₁ := Function.update s₀ 3 k
  set s₂ := Function.update s₁ 4 g
  have e1 : ((Prog.set 3 (.size (.sub (.reg 0) (.lit 1)))).run s₀).1 = s₁ := rfl
  have e2 : ((Prog.call stageProg [.reg 3, .reg 2] 4).run s₁).1 = s₂ := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, Expr.val]
    rw [show s₁ 3 = k by simp [s₁], show s₁ 2 = τ by simp [s₁, s₀, Store.ofList], stageProg_eval]
  have hk1 : k < 2 ^ S := by nlinarith
  have htk : tri k < 2 ^ S := lt_of_le_of_lt (Nat.div_le_self _ 2) hkk
  have c1 := Expr.cost_le s₀ S (.size (.sub (.reg 0) (.lit 1))) (by
    simp only [Expr.Small, Expr.val, s₀, Store.ofList, List.getD_cons_zero]
    and_intros <;> first | trivial | omega)
  simp only [Expr.nodes] at c1
  have c2 : ((Prog.call stageProg [.reg 3, .reg 2] 4).run s₁).2 ≤
      (k + 1) * (14 * (S + 1) ^ 2 + 1) + 7 := by
    rw [Prog.run_call']
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.val, cost_reg]
    rw [show s₁ 3 = k by simp [s₁], show s₁ 2 = τ by simp [s₁, s₀, Store.ofList]]
    have := stageProg_cost hτ htk hk1
    omega
  have v4 : s₂ 4 = g := by simp [s₂]
  have v3 : s₂ 3 = k := by simp [s₂, s₁]
  have v2 : s₂ 2 = τ := by simp [s₂, s₁, s₀, Store.ofList]
  have v1 : s₂ 1 = w := by simp [s₂, s₁, s₀, Store.ofList]
  have c3 := Expr.cost_le s₂ S (.eq (.reg 4) (.reg 3)) (by
    simp only [Expr.Small, Expr.val, v4, v3]
    have := stage_le k τ
    and_intros <;> first | trivial | omega)
  simp only [Expr.nodes] at c3
  show (bitonicPartnerProg.run s₀).2 ≤ _
  simp only [bitonicPartnerProg, Prog.run_seq, e1, e2, Prog.run_ite]
  simp only [Prog.run_set]
  have hl0 : Expr.cost s₂ (.lit 0) = 1 := rfl
  split
  · rw [hl0]
    omega
  · rename_i hne
    have hgk : g ≠ k := by
      intro h; apply hne; simp [Expr.val, v4, v3, h]
    have hgk' : g < k := lt_of_le_of_ne (stage_le k τ) hgk
    have hlo := tri_stage_le k τ
    have hhi := lt_tri_stage_succ hgk'
    rw [tri_succ] at hhi
    have hgg : g * (g + 1) < 2 ^ S :=
      lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) hkk
    have hp : 2 ^ (g + 2) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := bpRest_cost s₂ v1 v2 v4 hτ hgg h2S hlo hhi (by omega)
    have : (g + 4) ^ 3 ≤ (k + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega

end Uniform

end
