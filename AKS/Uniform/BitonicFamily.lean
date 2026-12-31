module
/-
  # Bitonic Sort as a Uniform Family

  `bitonicFamily`: bitonic sort on `2^(clog 2 n)` wires, as `XOR` layers, with partner and depth
  programs of cost at most `800 (b + 1)^3`. `bitonicUniform`: the same cut down to `n` wires,
  and `bitonicUniform_equiv`: its network is `bitonicNetwork n` up to swapping comparators on
  disjoint wires, so it sorts with the same depth and size.
-/

public import AKS.Uniform.BitonicProg
public import AKS.Uniform.RestrictFamily
public import AKS.Bitonic.Shrink

@[expose] public section

namespace Uniform

/-- `tri (clog 2 n)`, the number of layers, from input `n`. -/
def bitonicDepthProg : Prog :=
  .seq (.set 1 (.size (.sub (.reg 0) (.lit 1))))
    (.set 0 (.div (.mul (.reg 1) (.add (.reg 1) (.lit 1))) (.lit 2)))

theorem bitonicDepthProg_eval (n : ℕ) : bitonicDepthProg.eval [n] = tri (n - 1).size := rfl

/-- Facts about `k` from `2^k < 2^B`. -/
theorem bitonic_bounds {k B : ℕ} (hX : 2 ^ k < 2 ^ B) : k < B ∧ k * (k + 1) < 2 ^ (2 * B + 2) := by
  have hk : k < B := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hX
  refine ⟨hk, ?_⟩
  have hB : B < 2 ^ B := Nat.lt_two_pow_self
  have : k * (k + 1) ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
  have : B * B < 2 ^ B * 2 ^ B := Nat.mul_lt_mul'' hB hB
  have : 2 ^ B * 2 ^ B ≤ 2 ^ (2 * B + 2) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem bitonicDepthProg_cost (n : ℕ) :
    bitonicDepthProg.cost [n] ≤ 800 * ((maxIn (2 ^ Nat.clog 2 n :: [n])).size + 1) ^ 3 := by
  rw [clog_two_eq_size]
  set k := (n - 1).size
  set B := (maxIn (2 ^ k :: [n])).size
  set S := 2 * B + 2
  have hX : maxIn (2 ^ k :: [n]) < 2 ^ B := Nat.lt_size_self _
  have h1 : 2 ^ k ≤ maxIn (2 ^ k :: [n]) := le_maxIn (by simp)
  have h2 : n ≤ maxIn (2 ^ k :: [n]) := le_maxIn (by simp)
  obtain ⟨hk, hkk⟩ := bitonic_bounds (k := k) (B := B) (by omega)
  change k * (k + 1) < 2 ^ S at hkk
  have hBS : 2 ^ B ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 4 ≤ 2 ^ S := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk1 : k + 1 < 2 ^ S := by
    rcases Nat.eq_zero_or_pos k with h | h
    · omega
    · nlinarith
  have c1 := Expr.cost_le (Store.ofList [n]) S (.size (.sub (.reg 0) (.lit 1))) (by
    simp only [Expr.Small, Expr.val, Store.ofList, List.getD_cons_zero]
    and_intros <;> first | exact True.intro | omega)
  show (bitonicDepthProg.run (Store.ofList [n])).2 ≤ _
  simp only [bitonicDepthProg, Prog.run_seq, Prog.run_set]
  set s₁ := Function.update (Store.ofList [n]) 1
    (Expr.val (Store.ofList [n]) (.size (.sub (.reg 0) (.lit 1))))
  have v1 : s₁ 1 = k := by simp only [s₁, Function.update_self]; rfl
  have c2 := Expr.cost_le s₁ S (.div (.mul (.reg 1) (.add (.reg 1) (.lit 1))) (.lit 2)) (by
    simp only [Expr.Small, Expr.val, v1]
    and_intros <;> first | exact True.intro | omega)
  simp only [Expr.nodes] at c1 c2
  have hS : (S + 1) ^ 2 ≤ 9 * (B + 1) ^ 3 := by
    have : S + 1 ≤ 3 * (B + 1) := by omega
    calc (S + 1) ^ 2 ≤ (3 * (B + 1)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 9 * (B + 1) ^ 2 := by ring
      _ ≤ 9 * (B + 1) ^ 3 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by omega) (by omega))
  have : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  omega

theorem bitonicPartnerProg_cost' (n w τ : ℕ) (hw : w < 2 ^ Nat.clog 2 n) :
    bitonicPartnerProg.cost [n, w, τ] ≤
      800 * ((maxIn (2 ^ Nat.clog 2 n :: [n] ++ [w, τ])).size + 1) ^ 3 := by
  rw [clog_two_eq_size] at hw ⊢
  set k := (n - 1).size
  set L := 2 ^ k :: [n] ++ [w, τ]
  set B := (maxIn L).size
  set S := 2 * B + 2
  have hX : maxIn L < 2 ^ B := Nat.lt_size_self _
  have h1 : 2 ^ k ≤ maxIn L := le_maxIn (by simp [L])
  have h2 : n ≤ maxIn L := le_maxIn (by simp [L])
  have h3 : τ ≤ maxIn L := le_maxIn (by simp [L])
  obtain ⟨hk, hkk⟩ := bitonic_bounds (k := k) (B := B) (by omega)
  change k * (k + 1) < 2 ^ S at hkk
  have hBS : 2 ^ B * 2 ≤ 2 ^ S := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 4 ≤ 2 ^ S := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpk : 2 ^ (k + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ B := by positivity
  have := bitonicPartnerProg_cost (S := S) (n := n) (w := w) (τ := τ) (by omega) (by omega)
    (by omega) hkk (by change w + 2 ^ (k + 1) < 2 ^ S; omega)
  change bitonicPartnerProg.cost [n, w, τ] ≤
    (k + 1) * (14 * (S + 1) ^ 2 + 1) + 8 * (k + 4) ^ 3 + 40 * (S + 1) ^ 2 + 20 at this
  have hS : (S + 1) ^ 2 ≤ 9 * (B + 1) ^ 2 := by
    have : S + 1 ≤ 3 * (B + 1) := by omega
    calc (S + 1) ^ 2 ≤ (3 * (B + 1)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 9 * (B + 1) ^ 2 := by ring
  have hk3 : (k + 4) ^ 3 ≤ 27 * (B + 1) ^ 3 := by
    have : k + 4 ≤ 3 * (B + 1) := by omega
    calc (k + 4) ^ 3 ≤ (3 * (B + 1)) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 27 * (B + 1) ^ 3 := by ring
  have hB23 : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hkS : (k + 1) * (14 * (S + 1) ^ 2 + 1) ≤ (B + 1) * (126 * (B + 1) ^ 2 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- Bitonic sort on `2^(clog 2 n)` wires as a uniform family, indexed by `n`. -/
def bitonicFamily :
    Family (fun n ↦ 2 ^ Nat.clog 2 n) (fun n ↦ bitonicLayered (Nat.clog 2 n)) (fun n ↦ [n]) where
  partnerProg := bitonicPartnerProg
  depthProg := bitonicDepthProg
  c := 800
  d := 3
  partner_eval n w τ := by
    show bitonicPartnerProg.eval [n, w.val, τ] = _
    rw [bitonicPartnerProg_eval, ← clog_two_eq_size]
    exact bitonicPartnerVal_eq _ w τ
  depth_eval n := by rw [bitonicDepthProg_eval, bitonicLayered_length, clog_two_eq_size]
  partner_cost n w τ := bitonicPartnerProg_cost' n w τ w.isLt
  depth_cost n := bitonicDepthProg_cost n

theorem bitonic_le_wires (n : ℕ) : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n

theorem bitonic_size_wires (n : ℕ) : (2 ^ Nat.clog 2 n).size ≤ (maxIn (n :: [n])).size + 1 := by
  rw [Nat.size_pow, clog_two_eq_size]
  have := Nat.size_le_size (Nat.sub_le n 1)
  have : n.size ≤ (maxIn (n :: [n])).size := size_le_maxIn (by simp)
  omega

-- Closed-term extraction crashes the compiler here (unknown join point).
set_option compiler.extract_closed false in
/-- Bitonic sort cut down to `n` wires, as a uniform family indexed by `n`. -/
def bitonicUniform :
    Family (fun n ↦ n) (fun n ↦ (bitonicLayered (Nat.clog 2 n)).restrict n (bitonic_le_wires n))
      (fun n ↦ [n]) :=
  bitonicFamily.restrict (fun n ↦ n) bitonic_le_wires bitonic_size_wires 1 (fun _ ↦ rfl) .skip
    (fun _ ↦ rfl) 1 0 (fun n ↦ by simp [Prog.cost, Prog.run])

/-- The uniform network is `bitonicNetwork n` up to swapping comparators on disjoint wires. -/
theorem bitonicUniform_equiv (n : ℕ) :
    NetEquiv ((bitonicLayered (Nat.clog 2 n)).restrict n (bitonic_le_wires n)).net
      (bitonicNetwork n) := by
  rw [Layered.net_restrict]
  exact NetEquiv.restrictWires (xorNet_sortMasks_equiv _) n _

end Uniform

end
