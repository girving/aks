module
/-
  # Bitonic Partners as Arithmetic

  `bitonicPartnerVal k w τ`: wire `w`'s partner at layer `τ` of the `XOR` form of bitonic sort
  on `2^k` wires (`Uniform.xorNet k (sortMasks k)`), encoded as `encodeWire` does, using only
  `+ - * / %`, comparisons and powers of two. Layers of stage `g + 1` start at the triangular
  number `tri g`; `stage k τ` finds the stage, and the layer `r = τ - tri g` within it uses the
  cross mask `2^(g+1) - 1` when `r = 0` and the compare mask `2^(g-r)` otherwise.
-/

public import AKS.Uniform.Bitonic
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Uniform

/-! **XOR with masks** -/

theorem mul_two_pow_add_xor {e q a b : ℕ} (ha : a < 2 ^ e) (hb : b < 2 ^ e) :
    (2 ^ e * q + a) ^^^ b = 2 ^ e * q + (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _
    (Nat.xor_lt_two_pow ha hb), Nat.testBit_xor]
  by_cases hj : j < e
  · simp [hj]
  · have : b.testBit j = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [hj, this]

/-- The cross mask reflects the low `e` bits. -/
theorem xor_cross (w e : ℕ) : w ^^^ (2 ^ e - 1) = w / 2 ^ e * 2 ^ e + (2 ^ e - 1 - w % 2 ^ e) := by
  have hp : 0 < 2 ^ e := by positivity
  have hm := Nat.mod_lt w hp
  conv_lhs => rw [← Nat.div_add_mod w (2 ^ e)]
  rw [mul_two_pow_add_xor hm (by omega), xor_two_pow_sub_one hm, Nat.mul_comm]

/-- A single-bit mask flips bit `e`. -/
theorem xor_bit (w e : ℕ) :
    w ^^^ 2 ^ e = if w % (2 ^ e + 2 ^ e) < 2 ^ e then w + 2 ^ e else w - 2 ^ e := by
  have h2 : 2 ^ e + 2 ^ e = 2 ^ (e + 1) := two_pow_succ' e
  have hp : 0 < 2 ^ e := by positivity
  rw [h2]
  have hm := Nat.mod_lt w (show 0 < 2 ^ (e + 1) by positivity)
  have hb : 2 ^ e < 2 ^ (e + 1) := by omega
  conv_lhs => rw [← Nat.div_add_mod w (2 ^ (e + 1))]
  rw [mul_two_pow_add_xor hm hb]
  have hw := Nat.div_add_mod w (2 ^ (e + 1))
  split
  · rename_i ha
    have := two_pow_add_xor (a := 0) (b := w % 2 ^ (e + 1)) hp ha
    rw [Nat.zero_xor, Nat.add_zero] at this
    rw [Nat.xor_comm, this]
    omega
  · rename_i ha
    have hx : w % 2 ^ (e + 1) ^^^ 2 ^ e = w % 2 ^ (e + 1) - 2 ^ e := by
      have := two_pow_add_xor_two_pow_add (n := e) (a := w % 2 ^ (e + 1) - 2 ^ e) (b := 0)
        (by omega) hp
      simp only [Nat.add_zero, Nat.xor_zero] at this
      rw [show 2 ^ e + (w % 2 ^ (e + 1) - 2 ^ e) = w % 2 ^ (e + 1) by omega] at this
      exact this
    rw [hx]
    omega

/-! **Stages** -/

/-- The `i`-th triangular number: the layers before stage `i + 1`. -/
def tri (i : ℕ) : ℕ := i * (i + 1) / 2

theorem tri_succ (i : ℕ) : tri (i + 1) = tri i + (i + 1) := by
  unfold tri
  have : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
  rw [this]
  omega

theorem tri_mono {i j : ℕ} (h : i ≤ j) : tri i ≤ tri j := by
  unfold tri
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem length_sortMasks_tri (k : ℕ) : (sortMasks k).length = tri k := length_sortMasks k

/-- The number of complete stages before layer `τ`, capped at `k`. -/
def stage (k τ : ℕ) : ℕ := Nat.findGreatest (fun i ↦ tri i ≤ τ) k

theorem tri_stage_le (k τ : ℕ) : tri (stage k τ) ≤ τ :=
  Nat.findGreatest_spec (P := fun i ↦ tri i ≤ τ) (Nat.zero_le k) (by simp [tri])

theorem stage_le (k τ : ℕ) : stage k τ ≤ k := Nat.findGreatest_le k

theorem lt_tri_stage_succ {k τ : ℕ} (h : stage k τ < k) : τ < tri (stage k τ + 1) := by
  have := Nat.findGreatest_is_greatest (P := fun i ↦ tri i ≤ τ) (Nat.lt_succ_self _) h
  simp only [not_le] at this
  exact this

/-- The mask of layer `r` of stage `g + 1`. -/
def bitMask (g r : ℕ) : ℕ := if r = 0 then 2 ^ (g + 1) - 1 else 2 ^ (g - r)

theorem getElem?_mergeMasks : ∀ {g i : ℕ}, i < g → (mergeMasks g)[i]? = some (2 ^ (g - 1 - i))
  | g + 1, 0, _ => by simp [mergeMasks]
  | g + 1, i + 1, h => by
    simp only [mergeMasks, List.getElem?_cons_succ]
    rw [getElem?_mergeMasks (by omega)]
    congr 2
    omega

theorem sortMasks_prefix : ∀ {g k : ℕ}, g ≤ k → ∃ l, sortMasks k = sortMasks g ++ l
  | g, 0, h => ⟨[], by simp [show g = 0 by omega]⟩
  | g, k + 1, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact ⟨[], by simp⟩
    · obtain ⟨l, hl⟩ := sortMasks_prefix (g := g) (k := k) (by omega)
      exact ⟨l ++ ((2 ^ (k + 1) - 1) :: mergeMasks k), by simp [sortMasks, hl]⟩

theorem getElem?_sortMasks {g r k : ℕ} (hg : g < k) (hr : r ≤ g) :
    (sortMasks k)[tri g + r]? = some (bitMask g r) := by
  obtain ⟨l, hl⟩ := sortMasks_prefix (Nat.succ_le_of_lt hg)
  have hlen : tri g + r < (sortMasks (g + 1)).length := by
    rw [length_sortMasks_tri, tri_succ]; omega
  rw [hl, List.getElem?_append_left hlen, sortMasks, List.getElem?_append_right
    (by rw [length_sortMasks_tri]; omega), length_sortMasks_tri, Nat.add_sub_cancel_left]
  unfold bitMask
  cases r with
  | zero => simp
  | succ r =>
    simp only [List.getElem?_cons_succ, Nat.add_one_ne_zero, ↓reduceIte]
    rw [getElem?_mergeMasks (by omega)]
    congr 2
    omega

theorem getElem?_sortMasks_none {k τ : ℕ} (h : tri k ≤ τ) : (sortMasks k)[τ]? = none := by
  rw [List.getElem?_eq_none_iff, length_sortMasks_tri]; exact h

/-! **Partners** -/

/-- Wire `w`'s partner at layer `τ`, encoded: `0` for none, `p + 1` for wire `p`. -/
def bitonicPartnerVal (k w τ : ℕ) : ℕ :=
  if stage k τ = k then 0
  else if τ - tri (stage k τ) = 0 then
    w / 2 ^ (stage k τ + 1) * 2 ^ (stage k τ + 1) +
      (2 ^ (stage k τ + 1) - 1 - w % 2 ^ (stage k τ + 1)) + 1
  else if w % (2 ^ (stage k τ - (τ - tri (stage k τ))) + 2 ^ (stage k τ - (τ - tri (stage k τ))))
      < 2 ^ (stage k τ - (τ - tri (stage k τ))) then
    w + 2 ^ (stage k τ - (τ - tri (stage k τ))) + 1
  else w - 2 ^ (stage k τ - (τ - tri (stage k τ))) + 1

theorem Layer.xor_partner_of {k m : ℕ} (h : 0 < m ∧ m < 2 ^ k) (w : Fin (2 ^ k)) :
    (Layer.xor k m).partner w = some ⟨w.val ^^^ m, Nat.xor_lt_two_pow w.isLt h.2⟩ := by
  simp [Layer.xor, h]

/-- The `XOR` form of bitonic sort as a layered network. -/
def bitonicLayered (k : ℕ) : Layered (2 ^ k) := ⟨(sortMasks k).map (Layer.xor k)⟩

theorem bitonicLayered_net (k : ℕ) : (bitonicLayered k).net = xorNet k (sortMasks k) := rfl

theorem bitonicLayered_length (k : ℕ) : (bitonicLayered k).layers.length = tri k := by
  simp [bitonicLayered, length_sortMasks_tri]

theorem bitonicPartnerVal_eq (k : ℕ) (w : Fin (2 ^ k)) (τ : ℕ) :
    bitonicPartnerVal k w.val τ = encodeWire ((bitonicLayered k).partner τ w) := by
  unfold Layered.partner bitonicLayered
  simp only [List.getElem?_map]
  unfold bitonicPartnerVal
  set g := stage k τ with hg
  by_cases hk : g = k
  · simp only [hk, ↓reduceIte]
    rw [getElem?_sortMasks_none (by rw [← hk]; exact tri_stage_le k τ)]
    rfl
  · simp only [hk, ↓reduceIte]
    have hgk : g < k := lt_of_le_of_ne (stage_le k τ) hk
    have h1 := tri_stage_le k τ
    have h2 := lt_tri_stage_succ hgk
    rw [← hg] at h1 h2
    rw [tri_succ] at h2
    set r := τ - tri g with hr
    have hτ : τ = tri g + r := by omega
    rw [hτ, getElem?_sortMasks hgk (by omega)]
    have hmem : bitMask g r ∈ sortMasks k :=
      List.mem_of_getElem? (getElem?_sortMasks hgk (by omega))
    have hlt := sortMasks_lt hmem
    have hpos : 0 < bitMask g r := by
      unfold bitMask; split
      · have : 2 ≤ 2 ^ (g + 1) := Nat.le_self_pow (by omega) 2
        omega
      · positivity
    rw [Option.map_some, Option.bind_some, Layer.xor_partner_of ⟨hpos, hlt⟩]
    simp only [encodeWire]
    unfold bitMask
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]
      rw [xor_cross]
    · simp only [hr0, ↓reduceIte]
      rw [xor_bit]
      split <;> rfl

end Uniform

end
