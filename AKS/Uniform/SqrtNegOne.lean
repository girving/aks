module
/-
  # The Square Root of `-1` in the LPS Matrices

  `LPS.residue q` (`AKS/Deps/LPS.lean`) is the least `n = x q + y` with `x² + y² + 1 = 0` mod `q`,
  found by search. For a prime `q ≡ 5 mod 8`, `2` is not a square mod `q`, so by Euler's
  criterion `r = 2^((q - 1)/4)` squares to `-1`; then the least solution has `x = 0` and
  `y = min r (q - r)` (`residue_eq`), computable in polylog time by a modular power.
-/
public import AKS.Deps.LPS
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

@[expose] public section

namespace LPS

/-- `2^((q - 1)/4) % q`, a square root of `-1` mod `q` for primes `q ≡ 5 mod 8`. -/
def rootTwo (q : ℕ) : ℕ := 2 ^ ((q - 1) / 4) % q

/-- The smaller square root of `-1` mod `q`. -/
def sqrtNegOne (q : ℕ) : ℕ := min (rootTwo q) (q - rootTwo q)

variable {q : ℕ} [hq : Fact q.Prime]

theorem two_pow_half (h5 : q % 8 = 5) : (2 : ZMod q) ^ (q / 2) = -1 := by
  have hq2 : q ≠ 2 := by omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  rcases ZMod.pow_div_two_eq_neg_one_or_one q h2 with h | h
  · have hs := (ZMod.euler_criterion q h2).mpr h
    rw [ZMod.exists_sq_eq_two_iff hq2] at hs
    omega
  · exact h

theorem rootTwo_sq (h5 : q % 8 = 5) : ((rootTwo q : ℕ) : ZMod q) ^ 2 = -1 := by
  rw [rootTwo, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
    show (q - 1) / 4 * 2 = q / 2 by omega, two_pow_half h5]

theorem rootTwo_lt : rootTwo q < q := Nat.mod_lt _ hq.out.pos

theorem rootTwo_pos (h5 : q % 8 = 5) : 0 < rootTwo q := by
  rcases Nat.eq_zero_or_pos (rootTwo q) with h | h
  · have := rootTwo_sq h5
    rw [h, Nat.cast_zero, zero_pow two_ne_zero] at this
    have h1 : (1 : ZMod q) = 0 := by rw [← neg_eq_zero, ← this]
    exact absurd h1 one_ne_zero
  · exact h

theorem sqrtNegOne_lt (h5 : q % 8 = 5) : sqrtNegOne q < q := by
  have := rootTwo_lt (q := q); have := rootTwo_pos h5 (q := q)
  unfold sqrtNegOne; omega

theorem sub_rootTwo_cast : ((q - rootTwo q : ℕ) : ZMod q) = -((rootTwo q : ℕ) : ZMod q) := by
  rw [Nat.cast_sub rootTwo_lt.le, ZMod.natCast_self, zero_sub]

theorem sqrtNegOne_sq (h5 : q % 8 = 5) : ((sqrtNegOne q : ℕ) : ZMod q) ^ 2 = -1 := by
  unfold sqrtNegOne
  rcases min_choice (rootTwo q) (q - rootTwo q) with h | h <;> rw [h]
  · exact rootTwo_sq h5
  · rw [sub_rootTwo_cast, neg_sq, rootTwo_sq h5]

/-- A number below `q` squaring to `-1` is `r` or `q - r`. -/
theorem eq_of_sq {n : ℕ} (h5 : q % 8 = 5) (hn : n < q) (h : ((n : ℕ) : ZMod q) ^ 2 = -1) :
    n = rootTwo q ∨ n = q - rootTwo q := by
  have e : ((n : ZMod q) - rootTwo q) * ((n : ZMod q) + rootTwo q) = 0 := by
    have := rootTwo_sq h5 (q := q)
    linear_combination h - this
  rcases mul_eq_zero.mp e with e | e
  · left
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt rootTwo_lt] at e
    exact e
  · right
    rw [add_eq_zero_iff_eq_neg, ← sub_rootTwo_cast, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by have := rootTwo_pos h5 (q := q); omega)] at e
    exact e

theorem isResidue_iff {n : ℕ} (hn : n < q) :
    IsResidue q n ↔ ((n : ℕ) : ZMod q) ^ 2 = -1 := by
  unfold IsResidue
  rw [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn, Nat.cast_zero, zero_pow two_ne_zero, zero_add]
  constructor
  · rintro ⟨-, h⟩; linear_combination h
  · intro h
    refine ⟨lt_of_lt_of_le hn (by nlinarith [hq.out.two_le]), by linear_combination h⟩

/-- The least solution is `min r (q - r)`. -/
theorem residue_eq (h5 : q % 8 = 5) : residue q = sqrtNegOne q := by
  unfold residue
  rw [Nat.find_eq_iff]
  refine ⟨(isResidue_iff (sqrtNegOne_lt h5)).mpr (sqrtNegOne_sq h5), fun n hn h ↦ ?_⟩
  have hnq : n < q := lt_trans hn (sqrtNegOne_lt h5)
  rcases eq_of_sq h5 hnq ((isResidue_iff hnq).mp h) with e | e <;> unfold sqrtNegOne at hn <;>
    omega

end LPS

end
