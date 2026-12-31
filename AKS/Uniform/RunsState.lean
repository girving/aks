module
/-
  # The Run Merger on 0-1 Inputs

  The run merger's placement after `τ` layers is the network run on the labels, so its entries
  are read off 0-1 inputs: "label `> t`". On such an input the runs are sorted
  (`slotRow_gt_iff`), and through each level of bitonic merging every block stays a cyclic
  interval of trues: after the cross layer and `e - 1` half-cleaners, the sub-block of size
  `S = 2^(k + 1 - e)` holding a slot is the cyclic interval starting at `zs mod S` of length
  `S - min S (Z - o)`, where `Z` counts the zeros of the merge block, `o` is the sub-block's offset
  and `zs` the zeros of the slot's half (`midBit`). So every entry is O(1) arithmetic.

  - `sortedBit_apply_cross`: the cross layer takes sorted halves to `midBit _ 1`.
  - `midBit_apply`: a half-cleaner takes `midBit _ e` to `midBit _ (e + 1)`.
  - `midBit_last`: after the level the merge blocks are sorted.
-/

public import AKS.Uniform.RunsCount
public import AKS.Uniform.BitonicMath
public import AKS.Uniform.Exec

@[expose] public section

namespace Uniform

/-! **Arithmetic** -/

theorem half_split {x K : ℕ} (hK : 0 < K) :
    (x % (2 * K) < K → x / K = 2 * (x / (2 * K)) ∧ x % K = x % (2 * K)) ∧
    (K ≤ x % (2 * K) → x / K = 2 * (x / (2 * K)) + 1 ∧ x % K = x % (2 * K) - K) := by
  have h := Nat.div_add_mod x (2 * K)
  have hr := Nat.mod_lt x (show 0 < 2 * K by omega)
  set q := x / (2 * K)
  set r := x % (2 * K)
  have e : x = K * (2 * q) + r := by rw [← h]; ring
  refine ⟨fun hr' ↦ ?_, fun hr' ↦ ?_⟩
  · rw [e, Nat.mul_add_div hK, Nat.div_eq_of_lt hr', Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    simp
  · have e' : x = K * (2 * q + 1) + (r - K) := by rw [e]; rw [Nat.mul_add]; omega
    have hlt : r - K < K := by omega
    rw [e', Nat.mul_add_div hK, Nat.div_eq_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    simp

/-- Adding `y` within a block of `S` stays within every block of a multiple `M` of `S`. -/
theorem add_within {x y S M : ℕ} (hSM : S ∣ M) (hM : 0 < M) (h : x % S + y < S) :
    (x + y) / M = x / M ∧ (x + y) % M = x % M + y ∧ (x + y) % S = x % S + y := by
  have hS : 0 < S := by omega
  have hr := Nat.mod_lt x hM
  have lt : x % M + y < M := by
    have d := Nat.div_lt_div_of_lt_of_dvd hSM hr
    have e1 := Nat.div_add_mod (x % M) S
    have e2 := Nat.mul_div_cancel' hSM
    have m1 : x % M % S = x % S := Nat.mod_mod_of_dvd x hSM
    have := Nat.mul_le_mul_left S (Nat.succ_le_of_lt d)
    rw [Nat.mul_succ, e2] at this
    omega
  have e := Nat.div_add_mod x M
  have e' : x + y = M * (x / M) + (x % M + y) := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [e', Nat.mul_add_div hM, Nat.div_eq_of_lt lt, Nat.add_zero]
  · rw [e', Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (show y < S by omega), Nat.mod_eq_of_lt h]

theorem add_lt_of_mod {x y S M : ℕ} (hSM : S ∣ M) (hx : x < M) (h : x % S + y < S) : x + y < M := by
  have := (add_within hSM (by omega) h).2.1
  rw [Nat.mod_eq_of_lt hx] at this
  have := Nat.mod_lt (x + y) (show 0 < M by omega)
  omega

theorem mod_half {z H : ℕ} (hz : z < 2 * H) : z % H = if z < H then z else z - H := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Position `p` in a cyclic interval of `Z_S` starting at `z ≤ S`, as an offset from `z`. -/
def cyc (S z p : ℕ) : ℕ := if z ≤ p then p - z else p + S - z

/-- A half-cleaner on a cyclic interval: the lower half is where both halves are true. -/
theorem cyc_and {S H z loc X : ℕ} (hS : S = 2 * H) (hz : z < S) (hl : loc < H) :
    (cyc S z loc < S - min S X ∧ cyc S z (loc + H) < S - min S X) ↔
      cyc H (if z < H then z else z - H) loc < H - min H X := by
  subst hS; unfold cyc; split_ifs <;> omega

/-- A half-cleaner on a cyclic interval: the upper half is where either half is true. -/
theorem cyc_or {S H z loc X : ℕ} (hS : S = 2 * H) (hz : z < S) (hl : loc < H) :
    (cyc S z (loc + H) < S - min S X ∨ cyc S z loc < S - min S X) ↔
      cyc H (if z < H then z else z - H) loc < H - min H (X - H) := by
  subst hS; unfold cyc; split_ifs <;> omega

theorem bool_min (a b : Bool) : min a b = (a && b) := by cases a <;> cases b <;> rfl
theorem bool_max (a b : Bool) : max a b = (a || b) := by cases a <;> cases b <;> rfl

theorem Layer.xor_apply {K m : ℕ} (hm : 0 < m ∧ m < 2 ^ K) {α : Type*} [LinearOrder α]
    (v : Fin (2 ^ K) → α) (w : Fin (2 ^ K)) :
    (Layer.xor K m).apply v w =
      if w.val < w.val ^^^ m then min (v w) (v ⟨w.val ^^^ m, Nat.xor_lt_two_pow w.isLt hm.2⟩)
      else max (v w) (v ⟨w.val ^^^ m, Nat.xor_lt_two_pow w.isLt hm.2⟩) := by
  simp only [Layer.apply, Layer.xor, hm, and_self, ↓reduceDIte, Fin.lt_def]

/-! **States** -/

variable (D t a : ℕ)

/-- Rows `≤ t` of half block `b` at level `j`: runs `[b 2^j, (b + 1) 2^j)`. -/
def halfZeros (j b : ℕ) : ℕ := zeros D t (b * 2 ^ j) ((b + 1) * 2 ^ j)

/-- Before level `j`: blocks of `2^(a + j)` slots are sorted. -/
def sortedBit (j s : ℕ) : Bool := decide (halfZeros D t j (s / 2 ^ (a + j)) ≤ s % 2 ^ (a + j))

/-- After the first `e ≥ 1` layers of level `j`. -/
def midBit (j e s : ℕ) : Bool :=
  let S := 2 ^ (a + j + 1 - e)
  let off := s % 2 ^ (a + j + 1)
  let zl := halfZeros D t j (2 * (s / 2 ^ (a + j + 1)))
  let zr := halfZeros D t j (2 * (s / 2 ^ (a + j + 1)) + 1)
  let zs := if off < 2 ^ (a + j) then zl else zr
  decide (cyc S (zs % S) (off % S) < S - min S (zl + zr - (off - off % S)))

variable {D t a}

theorem halfZeros_le {R : ℕ} (hR : R ≤ D * 2 ^ a) (ht : t < R) (j b : ℕ) :
    halfZeros D t j b ≤ 2 ^ (a + j) := by
  have := zeros_le (i₀ := b * 2 ^ j) (i₁ := (b + 1) * 2 ^ j) hR ht
  have e : (b + 1) * 2 ^ j - b * 2 ^ j = 2 ^ j := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  rw [e, ← pow_add, Nat.add_comm j a] at this
  exact this

theorem halfZeros_succ (j B : ℕ) :
    halfZeros D t (j + 1) B = halfZeros D t j (2 * B) + halfZeros D t j (2 * B + 1) := by
  unfold halfZeros
  have e1 : B * 2 ^ (j + 1) = 2 * B * 2 ^ j := by rw [pow_succ]; ring
  have e2 : (B + 1) * 2 ^ (j + 1) = (2 * B + 1 + 1) * 2 ^ j := by rw [pow_succ]; ring
  rw [e1, e2, zeros_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))]

/-- After a level, its merge blocks are sorted. -/
theorem midBit_last (j s : ℕ) : midBit D t a j (a + j + 1) s = sortedBit D t a (j + 1) s := by
  unfold midBit sortedBit
  simp only [Nat.sub_self, pow_zero, Nat.mod_one, cyc, le_refl, ↓reduceIte, Nat.sub_zero,
    show a + (j + 1) = a + j + 1 by omega, halfZeros_succ]
  apply decide_eq_decide.mpr
  omega

theorem half_split' {x K P : ℕ} (hK : 0 < K) (hP : P = 2 * K) :
    (x % P < K → x / K = 2 * (x / P) ∧ x % K = x % P) ∧
    (K ≤ x % P → x / K = 2 * (x / P) + 1 ∧ x % K = x % P - K) := by
  subst hP; exact half_split hK

/-- The cross layer takes sorted halves to `midBit _ 1`. -/
theorem sortedBit_apply_cross {R l : ℕ} (hR : R ≤ D * 2 ^ a) (ht : t < R) {j : ℕ} (hj : j < l)
    (w : Fin (2 ^ (a + l))) :
    (Layer.xor (a + l) (2 ^ (a + j + 1) - 1)).apply (fun x ↦ sortedBit D t a j x.val) w =
      midBit D t a j 1 w.val := by
  have hK : 0 < 2 ^ (a + j) := by positivity
  have hP : 2 ^ (a + j + 1) = 2 * 2 ^ (a + j) := by rw [pow_succ]; ring
  have hle : 2 ^ (a + j + 1) ≤ 2 ^ (a + l) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm : 0 < 2 ^ (a + j + 1) - 1 ∧ 2 ^ (a + j + 1) - 1 < 2 ^ (a + l) := by omega
  rw [Layer.xor_apply hm]
  dsimp only
  rw [xor_cross]
  unfold midBit sortedBit
  simp only [Nat.add_sub_cancel]
  have hdvd : 2 ^ (a + j) ∣ 2 ^ (a + j + 1) := pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  generalize hx : w.val = x
  set K := 2 ^ (a + j)
  set P := 2 ^ (a + j + 1)
  have hPpos : 0 < P := by omega
  have hr := Nat.mod_lt x hPpos
  have hx' : x / P * P + x % P = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x P
  have lt : P - 1 - x % P < P := by omega
  have hp1 : (x / P * P + (P - 1 - x % P)) / P = x / P := by
    rw [Nat.mul_comm, Nat.mul_add_div hPpos, Nat.div_eq_of_lt lt, Nat.add_zero]
  have hp2 : (x / P * P + (P - 1 - x % P)) % P = P - 1 - x % P := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
  have zl := halfZeros_le hR ht j (2 * (x / P))
  have zr := halfZeros_le hR ht j (2 * (x / P) + 1)
  set ZL := halfZeros D t j (2 * (x / P))
  set ZR := halfZeros D t j (2 * (x / P) + 1)
  have mzl : ZL % K = if ZL < K then ZL else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show ZL = K by omega, Nat.mod_self]
  have mzr : ZR % K = if ZR < K then ZR else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show ZR = K by omega, Nat.mod_self]
  have sx := half_split' (x := x) hK hP
  have sp := half_split' (x := x / P * P + (P - 1 - x % P)) hK hP
  rw [hp1, hp2] at sp
  by_cases hl : x % P < K
  · obtain ⟨d1, m1⟩ := sx.1 hl
    obtain ⟨d2, m2⟩ := sp.2 (by omega)
    have cmp : x < x / P * P + (P - 1 - x % P) := by omega
    simp only [cmp, ↓reduceIte, hl, d1, m1, d2, m2, bool_min, ← Bool.decide_and]
    apply decide_eq_decide.mpr
    rw [mzl]
    unfold cyc
    split_ifs <;> omega
  · obtain ⟨d1, m1⟩ := sx.2 (by omega)
    obtain ⟨d2, m2⟩ := sp.1 (by omega)
    have cmp : ¬x < x / P * P + (P - 1 - x % P) := by omega
    simp only [cmp, ↓reduceIte, hl, d1, m1, d2, m2, bool_max, ← Bool.decide_or]
    apply decide_eq_decide.mpr
    rw [mzr]
    unfold cyc
    split_ifs <;> omega

/-- A half-cleaner takes `midBit _ e` to `midBit _ (e + 1)`. -/
theorem midBit_apply {l j e : ℕ} (hj : j < l) (he : 1 ≤ e) (he' : e ≤ a + j)
    (w : Fin (2 ^ (a + l))) :
    (Layer.xor (a + l) (2 ^ (a + j - e))).apply (fun x ↦ midBit D t a j e x.val) w =
      midBit D t a j (e + 1) w.val := by
  have hH : 0 < 2 ^ (a + j - e) := by positivity
  have hS : 2 ^ (a + j + 1 - e) = 2 * 2 ^ (a + j - e) := by
    rw [show a + j + 1 - e = a + j - e + 1 by omega, pow_succ]; ring
  have hlt : 2 ^ (a + j - e) < 2 ^ (a + l) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hm : 0 < 2 ^ (a + j - e) ∧ 2 ^ (a + j - e) < 2 ^ (a + l) := ⟨hH, hlt⟩
  have dSP : 2 ^ (a + j + 1 - e) ∣ 2 ^ (a + j + 1) := pow_dvd_pow 2 (by omega)
  have dSK : 2 ^ (a + j + 1 - e) ∣ 2 ^ (a + j) := pow_dvd_pow 2 (by omega)
  have dHS : 2 ^ (a + j - e) ∣ 2 ^ (a + j + 1 - e) := pow_dvd_pow 2 (by omega)
  have dHP : 2 ^ (a + j - e) ∣ 2 ^ (a + j + 1) := pow_dvd_pow 2 (by omega)
  rw [Layer.xor_apply hm]
  dsimp only
  rw [xor_bit, two_pow_succ', show a + j - e + 1 = a + j + 1 - e by omega]
  unfold midBit
  simp only [show a + j + 1 - (e + 1) = a + j - e by omega]
  generalize hx : w.val = x
  rw [Nat.mod_mod_of_dvd x dSP, Nat.mod_mod_of_dvd x dHP]
  set H := 2 ^ (a + j - e)
  set S := 2 ^ (a + j + 1 - e)
  set K := 2 ^ (a + j)
  set P := 2 ^ (a + j + 1)
  have hP : 0 < P := by positivity
  have hS0 : 0 < S := by omega
  have hxS := Nat.mod_lt x hS0
  have hxP := Nat.mod_lt x hP
  -- the zeros of the slot's half, and its residues
  have hxH : x % H = if x % S < H then x % S else x % S - H := by
    rw [← Nat.mod_mod_of_dvd x dHS, mod_half (by omega)]
  by_cases lo : x % S < H
  · obtain ⟨d1, m1, s1⟩ := add_within dSP hP (show x % S + H < S by omega)
    have kk : x % P < K ↔ x % P + H < K := by
      constructor
      · intro h
        exact add_lt_of_mod dSK h (by rw [Nat.mod_mod_of_dvd x dSP]; omega)
      · intro h; omega
    have cmp : x < x + H := by omega
    have s2 : (x % P + H) % S = x % S + H := by rw [← m1, Nat.mod_mod_of_dvd _ dSP, s1]
    simp only [lo, ↓reduceIte, cmp, d1, m1, s2, bool_min, ← Bool.decide_and, ← kk]
    set zs := if x % P < K then halfZeros D t j (2 * (x / P)) else halfZeros D t j (2 * (x / P) + 1)
    set Z := halfZeros D t j (2 * (x / P)) + halfZeros D t j (2 * (x / P) + 1)
    have hz := Nat.mod_lt zs hS0
    have hzH : zs % H = if zs % S < H then zs % S else zs % S - H := by
      rw [← Nat.mod_mod_of_dvd zs dHS, mod_half (by omega)]
    rw [hzH, hxH, show x % P + H - (x % S + H) = x % P - x % S by omega]
    simp only [lo, ↓reduceIte]
    exact decide_eq_decide.mpr (cyc_and hS hz lo)
  · have := Nat.mod_le x S
    obtain ⟨y, rfl⟩ : ∃ y, x = y + H := ⟨x - H, by omega⟩
    have hyS := Nat.mod_lt y hS0
    have fit : y % S + H < S := by
      by_contra hc
      have e := Nat.div_add_mod y S
      have e' : y + H = S * (y / S + 1) + (y % S + H - S) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have : (y + H) % S = y % S + H - S := by rw [e', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨d1, m1, s1⟩ := add_within dSP hP fit
    have kk : y % P + H < K ↔ y % P < K := by
      constructor
      · intro h; omega
      · intro h; exact add_lt_of_mod dSK h (by rw [Nat.mod_mod_of_dvd _ dSP]; omega)
    have cmp : ¬y + H < y := by omega
    have yPS : y % P % S = y % S := Nat.mod_mod_of_dvd y dSP
    have hxH' : (y + H) % H = y % S := by
      rw [hxH, s1]; simp only [show ¬y % S + H < H by omega, ↓reduceIte, Nat.add_sub_cancel]
    have hno : ¬y % S + H < H := by omega
    simp only [s1, hno, ↓reduceIte, Nat.add_sub_cancel, cmp, d1, m1, yPS, hxH', bool_max,
      ← Bool.decide_or, kk]
    set zs := if y % P < K then halfZeros D t j (2 * (y / P)) else halfZeros D t j (2 * (y / P) + 1)
    set Z := halfZeros D t j (2 * (y / P)) + halfZeros D t j (2 * (y / P) + 1)
    have hz := Nat.mod_lt zs hS0
    have hzH : zs % H = if zs % S < H then zs % S else zs % S - H := by
      rw [← Nat.mod_mod_of_dvd zs dHS, mod_half (by omega)]
    have := Nat.mod_le (y % P) S
    rw [yPS] at this
    rw [hzH, show y % P + H - y % S = y % P - y % S + H by omega, show y % P + H - (y % S + H) = y % P - y % S by omega, Nat.sub_add_eq]
    exact decide_eq_decide.mpr (cyc_or hS hz (by omega))

end Uniform

end
