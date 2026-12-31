module
/-
  # Short Gaps Between Primes `5 mod 8` under GRH

  Under GRH, primes in a residue class have gaps `O(√x log² x)`, so their relative gaps tend to
  `0` at an explicit rate. We need an explicit version: LPS expanders exist on `q + 1` vertices
  for primes `q ≡ 1 (mod 4)`, and the halvers built on them need such a `q` near every size. We
  take `q ≡ 5 (mod 8)`, for which `±2^((q-1)/4)` are the square roots of `-1` mod `q`, so the
  graph's matrices are explicit.

  Key result:
  - `exists_prime_five_mod_eight`: assuming GRH, for every `x ≥ 2^96` there is a prime
    `p ≡ 5 (mod 8)` with `x < p ≤ (1 + 1/64) x`

  Smaller `x` are left to an explicit list of primes.

  **Proof.** Take `b = ArithmeticFunction.vonMangoldt.residueClass (5 : ZMod 8)`, so
  `psiR b y` sums `Λ n` over `n ≤ y` with `n ≡ 5 (mod 8)`. Put `h = x / 128` and `y = x + 2h`,
  so `y = (1 + 1/64) x`, and `δ = 1/32`, so `1/2 + δ = 17/32`.
  1. *Sandwich* (`Sandwich.lean`): `psiR b x ≤ A` and `B ≤ psiR b y`, where
     `A = (psi1R b (x + h) - psi1R b x) / h` and `B = (psi1R b (x + 2h) - psi1R b (x + h)) / h`.
  2. *GRH* (`psi1R_residueClass_diff_bound`, `q = 8`, `a = 5`, `φ(8) = 4`): `A` and `B` are
     within `E₁`, `E₂` of `(x - 1 + h/2) / 4` and `(x + h - 1 + h/2) / 4`, so
     `psiR b y - psiR b x ≥ h / 4 - E₁ - E₂`. Since `h` is a fixed fraction of `x`, the `log`
     factors in `E₁`, `E₂` are constants (their arguments are at most `16 · 134`), so
     `E₁ + E₂ ≤ C · y ^ (17/32)` for an explicit `C`.
  3. *Prime powers*: if no prime `p ≡ 5 (mod 8)` lies in `(x, y]`, then
     `psiR b y - psiR b x` only sees prime powers `p^k` with `k ≥ 2`, so it is at most
     `ψ y - θ y ≤ 2 √y log y` (`Chebyshev.psi_sub_theta_eq_sum_not_prime`,
     `Chebyshev.psi_sub_theta_le`).
  4. *Numbers*: `h / 4 > C · y ^ (17/32) + 2 √y log y` for `x ≥ 2^96`, a contradiction. Both
     sides scale with `x` as powers (and one `log`), so it suffices to compare growth rates and
     check at `x = 2^96`. Numerically the left side exceeds the right by a factor of about 250
     there, so crude bounds on the constants are fine (`log 2 < 7/10`, `log y ≤ y ^ (1/32)` …).
-/

public import AKS.PrimeGap.PsiAP
public import AKS.PrimeGap.Sandwich
public import Mathlib.NumberTheory.Chebyshev

@[expose] public noncomputable section

open Real Finset
open scoped Chebyshev

namespace PrimeGap

/-- The von Mangoldt function on `n ≡ 5 (mod 8)`. -/
abbrev b58 : ℕ → ℝ := ArithmeticFunction.vonMangoldt.residueClass (5 : ZMod 8)

theorem b58_nonneg (n : ℕ) : 0 ≤ b58 n := ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n

theorem log_le_of_le_exp {t c : ℝ} (ht : 0 < t) (h : t ≤ exp c) : log t ≤ c :=
  (log_le_iff_le_exp ht).2 h

theorem le_exp_nine : (4320 : ℝ) ≤ exp 9 := by
  have he := Real.exp_one_gt_d9
  have h9 : exp 9 = exp 1 ^ 9 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h9]
  calc (4320 : ℝ) ≤ 2.7182818283 ^ 9 := by norm_num
    _ ≤ exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) he.le 9

theorem le_exp_five : (135 : ℝ) ≤ exp 5 := by
  have he := Real.exp_one_gt_d9
  have h5 : exp 5 = exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h5]
  calc (135 : ℝ) ≤ 2.7182818283 ^ 5 := by norm_num
    _ ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he.le 5

/-- One GRH error term, with `δ = 1/32`, when `h` is a fixed fraction of `u`. -/
theorem err_le {u h Y : ℝ} (hu : 0 ≤ u) (hh : 0 < h) (hY : u + h ≤ Y)
    (ht1 : 1 ≤ (u + h) / h + 5) (ht2 : (u + h) / h + 5 ≤ 135) :
    2880 / (1 / 32 : ℝ) ^ 2 * (u + h) ^ (1 / 2 + 1 / 32 : ℝ) *
        log (4 * ((8 : ℕ) : ℝ) * ((u + h) / h + 5)) * log ((u + h) / h + 5) ≤
      132710400 * Y ^ (17 / 32 : ℝ) := by
  set t := (u + h) / h + 5
  have hl1 : log (4 * ((8 : ℕ) : ℝ) * t) ≤ 9 := by
    refine log_le_of_le_exp (by push_cast; positivity) (le_trans ?_ le_exp_nine)
    push_cast; linarith
  have hl2 : log t ≤ 5 := log_le_of_le_exp (by linarith) (le_trans ht2 le_exp_five)
  have hl1' : 0 ≤ log (4 * ((8 : ℕ) : ℝ) * t) := log_nonneg (by push_cast; linarith)
  have hl2' : 0 ≤ log t := log_nonneg ht1
  have hp : (u + h) ^ (1 / 2 + 1 / 32 : ℝ) ≤ Y ^ (17 / 32 : ℝ) := by
    rw [show (1 / 2 + 1 / 32 : ℝ) = 17 / 32 by norm_num]
    exact rpow_le_rpow (by linarith) hY (by norm_num)
  have hYn : 0 ≤ Y ^ (17 / 32 : ℝ) := rpow_nonneg (by linarith) _
  calc 2880 / (1 / 32 : ℝ) ^ 2 * (u + h) ^ (1 / 2 + 1 / 32 : ℝ) * log (4 * ((8 : ℕ) : ℝ) * t) *
        log t
      ≤ 2880 / (1 / 32 : ℝ) ^ 2 * Y ^ (17 / 32 : ℝ) * 9 * 5 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hl1 hl1'
          (mul_nonneg (by norm_num) hYn)) hl2 hl2' (mul_nonneg (mul_nonneg (by norm_num) hYn)
          (by norm_num))
    _ = 132710400 * Y ^ (17 / 32 : ℝ) := by ring

/-- **GRH lower bound.** The `Λ`-mass of `n ≡ 5 (mod 8)` in `(x, 65x/64]`. -/
theorem mass_ge (hGRH : DirichletLNonvanishingRightOfHalf) {x : ℝ} (hx : 1 ≤ x) :
    x / 512 - 2 * 132710400 * (65 / 64 * x) ^ (17 / 32 : ℝ) ≤
      psiR b58 (65 / 64 * x) - psiR b58 x := by
  set h := x / 128 with hh_def
  have hh : 0 < h := by positivity
  have hφ : ((Nat.totient 8 : ℕ) : ℝ) = 4 := by rw [show Nat.totient 8 = 4 by decide]; norm_num
  have h5 : IsUnit (5 : ZMod 8) := IsUnit.of_mul_eq_one 5 (by decide)
  have hY : x + h + h = 65 / 64 * x := by rw [hh_def]; ring
  have A := psi1R_residueClass_diff_bound hGRH 8 (5 : ZMod 8) h5 (x := x) (h := h)
    (δ := 1 / 32) hx hh (by norm_num) (by norm_num)
  have B := psi1R_residueClass_diff_bound hGRH 8 (5 : ZMod 8) h5 (x := x + h) (h := h)
    (δ := 1 / 32) (by linarith) hh (by norm_num) (by norm_num)
  have r1 : (x + h) / h + 5 = 134 := by rw [hh_def]; field_simp; ring
  have r2 : (x + h + h) / h + 5 = 135 := by rw [hh_def]; field_simp; ring
  have eA := err_le (u := x) (Y := x + h + h) (by linarith) hh (by linarith)
    (by rw [r1]; norm_num) (by rw [r1]; norm_num)
  have eB := err_le (u := x + h) (Y := x + h + h) (by linarith) hh le_rfl
    (by rw [r2]; norm_num) r2.le
  have sA := psiR_le_psi1R_diff b58_nonneg (by linarith : (0 : ℝ) ≤ x) hh
  have sB := psi1R_diff_le_psiR b58_nonneg (by linarith : (0 : ℝ) ≤ x + h) hh
  rw [hφ] at A B
  have A' := (abs_le.mp A).2
  have B' := (abs_le.mp B).1
  rw [← hY]
  simp only [b58] at sA sB ⊢
  linarith

/-- Without a prime `p ≡ 5 (mod 8)` in `(x, y]`, only prime powers contribute. -/
theorem mass_le_of_no_prime {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hno : ∀ p : ℕ, p.Prime → p % 8 = 5 → x < p → (p : ℝ) ≤ y → False) :
    psiR b58 y - psiR b58 x ≤ ψ y - θ y := by
  have hsub : Icc 1 ⌊x⌋₊ ⊆ Icc 1 ⌊y⌋₊ := Icc_subset_Icc le_rfl (Nat.floor_mono hxy)
  have hdiff : psiR b58 y - psiR b58 x = ∑ n ∈ Icc 1 ⌊y⌋₊ \ Icc 1 ⌊x⌋₊, b58 n := by
    unfold psiR; rw [← sum_sdiff hsub]; ring
  have hpt : ∀ n ∈ Icc 1 ⌊y⌋₊ \ Icc 1 ⌊x⌋₊,
      b58 n ≤ if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
    intro n hn
    rw [mem_sdiff, mem_Icc, mem_Icc] at hn
    by_cases hp : n.Prime
    · rw [ite_eq_right (not_not.mpr hp)]
      have hxn : x < n := by
        have : ⌊x⌋₊ < n := by omega
        exact (Nat.floor_lt hx).mp this
      have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp hn.1.2
      have h4 : n % 8 ≠ 5 := fun h4 ↦ hno n hp h4 hxn hny
      have hz : ¬ ((n : ZMod 8) = 5) := by
        intro hz
        apply h4
        have := (ZMod.natCast_eq_natCast_iff' n 5 8).mp (by simpa using hz)
        simpa using this
      simp only [b58, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
        Set.mem_ofPred_eq, hz, ite_false, le_refl]
    · rw [ite_eq_left hp]
      exact ArithmeticFunction.vonMangoldt.residueClass_le _ n
  rw [hdiff, Chebyshev.psi_sub_theta_eq_sum_not_prime, sum_filter]
  calc ∑ n ∈ Icc 1 ⌊y⌋₊ \ Icc 1 ⌊x⌋₊, b58 n
      ≤ ∑ n ∈ Icc 1 ⌊y⌋₊ \ Icc 1 ⌊x⌋₊,
          (if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0) := sum_le_sum hpt
    _ ≤ ∑ n ∈ Ioc 0 ⌊y⌋₊, (if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [mem_sdiff, mem_Icc] at hn
          rw [mem_Ioc]; omega
        · intro n _ _
          split_ifs
          all_goals first | exact ArithmeticFunction.vonMangoldt_nonneg | exact le_rfl

/-- The numbers: beyond `2^96` the GRH mass beats the prime powers. -/
theorem numbers {x : ℝ} (hx : 2 ^ 96 ≤ x) :
    2 * √(65 / 64 * x) * log (65 / 64 * x) <
      x / 512 - 2 * 132710400 * (65 / 64 * x) ^ (17 / 32 : ℝ) := by
  set Y := 65 / 64 * x with hY_def
  have hY : (2 : ℝ) ^ 96 ≤ Y := by rw [hY_def]; linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hlog : log Y ≤ Y ^ (1 / 32 : ℝ) / (1 / 32) := log_le_rpow_div hY0.le (by norm_num)
  have hsq : √Y * Y ^ (1 / 32 : ℝ) = Y ^ (17 / 32 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_add hY0]; norm_num
  have hsplit : Y = Y ^ (15 / 32 : ℝ) * Y ^ (17 / 32 : ℝ) := by
    rw [← rpow_add hY0]; norm_num
  have h45 : (2 : ℝ) ^ 45 ≤ Y ^ (15 / 32 : ℝ) := by
    calc (2 : ℝ) ^ 45 = ((2 : ℝ) ^ 96) ^ (15 / 32 : ℝ) := by
          rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      _ ≤ Y ^ (15 / 32 : ℝ) := rpow_le_rpow (by positivity) hY (by norm_num)
  have hP : 0 < Y ^ (17 / 32 : ℝ) := rpow_pos_of_pos hY0 _
  have hs0 : 0 ≤ √Y := sqrt_nonneg Y
  have hpp : 2 * √Y * log Y ≤ 64 * Y ^ (17 / 32 : ℝ) := by
    calc 2 * √Y * log Y ≤ 2 * √Y * (Y ^ (1 / 32 : ℝ) / (1 / 32)) := by gcongr
      _ = 64 * (√Y * Y ^ (1 / 32 : ℝ)) := by ring
      _ = 64 * Y ^ (17 / 32 : ℝ) := by rw [hsq]
  have hx' : x / 512 = Y / 520 := by rw [hY_def]; ring
  rw [hx']
  have : 520 * (2 * 132710400 + 64) * Y ^ (17 / 32 : ℝ) < Y := by
    calc 520 * (2 * 132710400 + 64) * Y ^ (17 / 32 : ℝ) < 2 ^ 45 * Y ^ (17 / 32 : ℝ) := by
          gcongr; norm_num
      _ ≤ Y ^ (15 / 32 : ℝ) * Y ^ (17 / 32 : ℝ) := by gcongr
      _ = Y := hsplit.symm
  linarith

/-- Assuming GRH, primes `5 mod 8` have relative gaps at most `1/64` beyond `2^96`. -/
theorem exists_prime_five_mod_eight (hGRH : DirichletLNonvanishingRightOfHalf) {x : ℝ}
    (hx : 2 ^ 96 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p % 8 = 5 ∧ x < p ∧ (p : ℝ) ≤ (1 + 1 / 64) * x := by
  rw [show (1 + 1 / 64 : ℝ) = 65 / 64 by norm_num]
  by_contra hne
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hno : ∀ p : ℕ, p.Prime → p % 8 = 5 → x < p → (p : ℝ) ≤ 65 / 64 * x → False :=
    fun p hp h4 hxp hpy ↦ hne ⟨p, hp, h4, hxp, hpy⟩
  have h1 := mass_ge hGRH hx1
  have h2 := mass_le_of_no_prime (by linarith) (by linarith) hno
  have h3 := Chebyshev.psi_sub_theta_le (x := 65 / 64 * x) (by linarith)
  have h4 := numbers hx
  linarith

end PrimeGap

end
