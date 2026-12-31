module
/-
  # Polynomial Bounds in the Bit Length

  `PolyLe x b c d` says `x ≤ c (b + 1)^d`: `x` is polynomial in the bit length `b`, with explicit
  constants. Bounds add, grow with their constants, and compose: a bound in `b'` whose `b'` is
  itself bounded in `b` is a bound in `b` (`PolyLe.comp`). Cost proofs of composite programs
  chain these instead of expanding polynomials by hand.
-/

public import Mathlib.Tactic.Ring

@[expose] public section

namespace Uniform

/-- `x ≤ c (b + 1)^d`. -/
def PolyLe (x b c d : ℕ) : Prop := x ≤ c * (b + 1) ^ d

namespace PolyLe

variable {x y b b' c c' c₁ c₂ d d' d₁ d₂ : ℕ}

theorem one_le_pow (b d : ℕ) : 1 ≤ (b + 1) ^ d := Nat.one_le_pow _ _ (by omega)

theorem const (k b : ℕ) : PolyLe k b k 0 := by simp [PolyLe]

theorem self (b : ℕ) : PolyLe b b 1 1 := by simp [PolyLe]

theorem of_le (h : x ≤ y) (hy : PolyLe y b c d) : PolyLe x b c d := h.trans hy

theorem mono (h : PolyLe x b c d) (hc : c ≤ c') (hd : d ≤ d') : PolyLe x b c' d' :=
  h.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd))

theorem base (h : PolyLe x b c d) (hb : b ≤ b') : PolyLe x b' c d :=
  h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))

theorem add (h₁ : PolyLe x b c₁ d₁) (h₂ : PolyLe y b c₂ d₂) : PolyLe (x + y) b (c₁ + c₂) (max d₁ d₂) := by
  have a := h₁.mono le_rfl (le_max_left d₁ d₂)
  have e := h₂.mono le_rfl (le_max_right d₁ d₂)
  unfold PolyLe at *
  rw [Nat.add_mul]
  omega

theorem add_const (h : PolyLe x b c d) (k : ℕ) : PolyLe (x + k) b (c + k) d := by
  have := (h.add (const k b)).mono le_rfl (by omega : max d 0 ≤ d)
  exact this

/-- A bound in `b'`, where `b'` is bounded in `b`, is a bound in `b`. -/
theorem comp (hb : PolyLe b' b c₁ d₁) (h : PolyLe x b' c₂ d₂) :
    PolyLe x b (c₂ * (c₁ + 1) ^ d₂) (d₁ * d₂) := by
  unfold PolyLe at *
  have h1 : b' + 1 ≤ (c₁ + 1) * (b + 1) ^ d₁ := by
    have := one_le_pow b d₁
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc x ≤ c₂ * (b' + 1) ^ d₂ := h
    _ ≤ c₂ * ((c₁ + 1) * (b + 1) ^ d₁) ^ d₂ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = c₂ * (c₁ + 1) ^ d₂ * (b + 1) ^ (d₁ * d₂) := by rw [Nat.mul_pow, ← pow_mul]; ring

end PolyLe

end Uniform

end
