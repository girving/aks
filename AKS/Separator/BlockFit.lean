module
/-
  # Block Separators Fitted to a Size

  `LPS.SepCfg`: a configuration of per-round LPS degrees. On `2 m` wires its network is
  `LPS.sepNet` on `R = ⌈2m / (q + 1)⌉` rows, with `q` the next prime `5 (mod 8)` after `m / H`,
  cut down to `2 m` wires (`LPS.SepCfg.fitNet`).

  Key results:
  - `LPS.SepCfg.fitNet_isSeparator`
  - `LPS.SepCfg.fitNet_depth_le`
-/

public import AKS.Separator.LPSSep
public import AKS.PrimeGap.GapGRH
public import AKS.Misc.Floor

@[expose] public section

open Finset

namespace LPS

/-- A configuration of per-round LPS degrees whose block network is a separator for fractions
    `γ ≥ γmin`: the damped mixing condition (`SepCond`) at the fewest rows `Rlo` and the block
    threshold `γmin (1 - 1 / Rlo)`. Sizes `2 m ≥ 2 X₀ H` use at most `2 H` rows. -/
structure SepCfg where
  P : Primes
  T : ℕ
  a : ℕ → ℕ
  l : ℕ → ℕ
  c : ℕ
  /-- The bitonic sort of small sizes is on `2^cb` wires. -/
  cb : ℕ
  H : ℕ
  Rlo : ℕ
  X₀ : ℕ
  ε : ℚ
  γmin : ℚ
  κ : ℚ
  p₀ : ℚ
  βu : ℕ → ℚ
  hl : ∀ t, P.p t + 1 ≤ 2 ^ l t
  ha : ∀ t, 2 * H ≤ (P.p t + 1) * 2 ^ a t
  hR : 2 * H ≤ 2 ^ c
  hcb : 2 * (X₀ * H) ≤ 2 ^ cb
  hcD : cb * (cb + 1) / 2 ≤ c * (c + 1) / 2 +
    ∑ t ∈ range T, (l t * a t + l t * (l t + 1) / 2)
  hX₀ : 7362 ≤ X₀
  hpX : ∀ t, P.p t < X₀
  hRlo0 : 0 < Rlo
  hRlo : Rlo * (65 * X₀ + 64) ≤ 128 * X₀ * H
  hε : 0 < ε
  hγmin2 : γmin ≤ 1 / 2
  hT : 1 ≤ T
  hβu : ∀ t, 0 ≤ βu t
  hβu2 : ∀ t, 4 * P.p t ≤ βu t ^ 2 * (P.p t + 1) ^ 2
  cond : SepCond ε (γmin * (1 - 1 / Rlo)) (2 / Rlo) p₀ κ (P.B T) (P.Q βu Rlo T) (P.Δ Rlo T)
    (P.dl Rlo (T - 1))

namespace SepCfg

variable (C : SepCfg)

/-- Depth: the first sort on `2^c` wires and the `T` run mergers. -/
def depth : ℕ := C.c * (C.c + 1) / 2 + ∑ t ∈ range C.T, (C.l t * C.a t + C.l t * (C.l t + 1) / 2)

theorem H_pos : 0 < C.H := by
  rcases Nat.eq_zero_or_pos C.H with h | h
  · have h1 := C.hRlo
    rw [h, Nat.mul_zero] at h1
    have := Nat.mul_pos C.hRlo0 (show 0 < 65 * C.X₀ + 64 by omega)
    omega
  · exact h

theorem γ'_pos : 0 < C.γmin * (1 - 1 / C.Rlo) := C.cond.hp₀.trans_le C.cond.hp₀γ

theorem hγmin : 0 < C.γmin := by
  have h1 := C.γ'_pos
  have hR : (0 : ℚ) < C.Rlo := by exact_mod_cast C.hRlo0
  have h3 : 0 ≤ 1 - 1 / (C.Rlo : ℚ) := by
    rw [sub_nonneg, div_le_one hR]; exact_mod_cast C.hRlo0
  by_contra h
  have := mul_le_mul_of_nonneg_right (not_lt.mp h) h3
  rw [zero_mul] at this
  linarith

variable {C}

theorem le_div_H {m : ℕ} (hm : C.X₀ * C.H ≤ m) : C.X₀ ≤ m / C.H :=
  (Nat.le_div_iff_mul_le C.H_pos).mpr hm

/-- The column count less one: the next prime `5 (mod 8)` after `m / H`. -/
def fitQ (m : ℕ) (hm : C.X₀ * C.H ≤ m) : ℕ :=
  PrimeGap.nextPrime (m / C.H) (C.hX₀.trans (le_div_H hm))

theorem fitQ_spec (m : ℕ) (hm : C.X₀ * C.H ≤ m) :
    (fitQ m hm).Prime ∧ fitQ m hm % 4 = 1 ∧ m / C.H < fitQ m hm ∧
      64 * fitQ m hm ≤ 65 * (m / C.H) := by
  have h := PrimeGap.nextPrime_spec (m / C.H) (C.hX₀.trans (le_div_H hm))
  exact ⟨h.1, by unfold fitQ; omega, h.2.2⟩

theorem fitQ_ne (m : ℕ) (hm : C.X₀ * C.H ≤ m) (t : ℕ) : C.P.p t ≠ fitQ m hm := by
  have h := (fitQ_spec m hm).2.2.1
  have := le_div_H hm
  have := C.hpX t
  omega

/-- The rows `⌈2 m / (q + 1)⌉`. -/
def fitR (m : ℕ) (hm : C.X₀ * C.H ≤ m) : ℕ := (2 * m + fitQ m hm) / (fitQ m hm + 1)

/-- The wires dropped on each side. -/
def fitLo (m : ℕ) (hm : C.X₀ * C.H ≤ m) : ℕ := (fitR m hm * (fitQ m hm + 1) - 2 * m) / 2

theorem fitR_bounds (m : ℕ) (hm : C.X₀ * C.H ≤ m) :
    2 * m ≤ fitR m hm * (fitQ m hm + 1) ∧ fitR m hm * (fitQ m hm + 1) < 2 * m + (fitQ m hm + 1) := by
  set q := fitQ m hm
  have e := Nat.div_add_mod (2 * m + q) (q + 1)
  have r := Nat.mod_lt (2 * m + q) (show 0 < q + 1 by omega)
  change 2 * m ≤ (2 * m + q) / (q + 1) * (q + 1) ∧ (2 * m + q) / (q + 1) * (q + 1) < 2 * m + (q + 1)
  rw [Nat.mul_comm ((2 * m + q) / (q + 1))]
  omega

theorem fitR_le (m : ℕ) (hm : C.X₀ * C.H ≤ m) : fitR m hm ≤ 2 * C.H := by
  have hb := (fitR_bounds m hm).2
  have hq := (fitQ_spec m hm).2.2.1
  set q := fitQ m hm
  set R := fitR m hm
  -- `m < H (m / H + 1) ≤ H q`
  have h1 : m < C.H * (m / C.H + 1) := by
    rw [Nat.mul_add_one]; have := Nat.lt_div_mul_add (a := m) C.H_pos; linarith [Nat.mul_comm C.H (m / C.H)]
  have h2 : C.H * (m / C.H + 1) ≤ C.H * q := Nat.mul_le_mul_left _ hq
  by_contra hR
  have : (2 * C.H + 1) * (q + 1) ≤ R * (q + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem fitR_ge (m : ℕ) (hm : C.X₀ * C.H ≤ m) : C.Rlo ≤ fitR m hm := by
  have hb := (fitR_bounds m hm).1
  have hq := (fitQ_spec m hm).2.2.2
  have hx := le_div_H hm
  have hxm : m / C.H * C.H ≤ m := Nat.div_mul_le_self _ _
  set q := fitQ m hm
  set R := fitR m hm
  set x := m / C.H
  have hR := C.hRlo
  -- `Rlo (65 x + 64) ≤ 128 x H`
  have k1 : C.Rlo * (65 * x + 64) * C.X₀ ≤ C.Rlo * (65 * C.X₀ + 64) * x := by
    have : (65 * x + 64) * C.X₀ ≤ (65 * C.X₀ + 64) * x := by nlinarith
    calc C.Rlo * (65 * x + 64) * C.X₀ = C.Rlo * ((65 * x + 64) * C.X₀) := by ring
      _ ≤ C.Rlo * ((65 * C.X₀ + 64) * x) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have k2 : C.Rlo * (65 * C.X₀ + 64) * x ≤ 128 * C.X₀ * C.H * x := Nat.mul_le_mul_right _ hR
  have k3 : C.Rlo * (65 * x + 64) ≤ 128 * x * C.H := by
    have hX : 0 < C.X₀ := by have := C.hX₀; omega
    have : C.Rlo * (65 * x + 64) * C.X₀ ≤ 128 * x * C.H * C.X₀ := by
      calc _ ≤ _ := k1.trans k2
        _ = 128 * x * C.H * C.X₀ := by ring
    exact Nat.le_of_mul_le_mul_right this hX
  -- `64 Rlo (q + 1) ≤ Rlo (65 x + 64) ≤ 128 x H ≤ 128 m ≤ 64 R (q + 1)`
  have k4 : 64 * (C.Rlo * (q + 1)) ≤ C.Rlo * (65 * x + 64) := by
    have : 64 * (q + 1) ≤ 65 * x + 64 := by omega
    calc 64 * (C.Rlo * (q + 1)) = C.Rlo * (64 * (q + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have k5 : C.Rlo * (q + 1) ≤ R * (q + 1) := by
    have : 128 * x * C.H ≤ 128 * m := by
      calc 128 * x * C.H = 128 * (x * C.H) := by ring
        _ ≤ 128 * m := Nat.mul_le_mul_left _ hxm
    omega
  exact Nat.le_of_mul_le_mul_right k5 (by omega)

theorem fitLo_add (m : ℕ) (hm : C.X₀ * C.H ≤ m) :
    fitLo m hm + 2 * m + fitLo m hm = fitR m hm * (fitQ m hm + 1) := by
  have hb := (fitR_bounds m hm).1
  have hodd : fitQ m hm % 2 = 1 := by have := (fitQ_spec m hm).2.1; omega
  have heven : (fitR m hm * (fitQ m hm + 1)) % 2 = 0 := by
    rw [Nat.mul_mod, show (fitQ m hm + 1) % 2 = 0 by omega, Nat.mul_zero, Nat.zero_mod]
  unfold fitLo
  omega

theorem fitLo_lt (m : ℕ) (hm : C.X₀ * C.H ≤ m) : fitLo m hm < fitQ m hm + 1 := by
  have hb := (fitR_bounds m hm).2
  have := fitLo_add m hm
  omega

theorem fitR_pos (m : ℕ) (hm : C.X₀ * C.H ≤ m) : 0 < fitR m hm :=
  lt_of_lt_of_le C.hRlo0 (fitR_ge m hm)

theorem fitR_le_pow (m : ℕ) (hm : C.X₀ * C.H ≤ m) : fitR m hm ≤ 2 ^ C.c := by
  have := fitR_le m hm; have := C.hR
  omega

/-- The fitted network on `2 m` wires. -/
def fitNet (m : ℕ) (hm : C.X₀ * C.H ≤ m) : ComparatorNetwork (2 * m) :=
  haveI : Fact (fitQ m hm).Prime := ⟨(fitQ_spec m hm).1⟩
  (sepNet C.P (fitQ_ne m hm) C.T (fitR m hm) C.c (fitR_le_pow m hm) C.a C.l).window
    (fitLo m hm) (2 * m)

theorem fitNet_depth_le (m : ℕ) (hm : C.X₀ * C.H ≤ m) : (fitNet m hm).depth ≤ C.depth := by
  have : Fact (fitQ m hm).Prime := ⟨(fitQ_spec m hm).1⟩
  exact (window_depth_le (by have := fitLo_add m hm; omega) _).trans
    (sepNet_depth_le _ _ _ _ _ _ _ _)

/-- At every size above the threshold the fitted network is a `(γ, ε)`-separator for every
    `γmin ≤ γ ≤ 1/2`. -/
theorem fitNet_isSeparator (m : ℕ) (hm : C.X₀ * C.H ≤ m) {γ : ℚ} (hγ : C.γmin ≤ γ)
    (hγ2 : γ ≤ 1 / 2) : IsSeparator (fitNet m hm) γ C.ε := by
  have : Fact (fitQ m hm).Prime := ⟨(fitQ_spec m hm).1⟩
  have hn := fitLo_add m hm
  have hlo := fitLo_lt m hm
  have hb := fitR_bounds m hm
  have hRge := fitR_ge m hm
  have hRle := fitR_le m hm
  have hR0 := fitR_pos m hm
  set q := fitQ m hm
  set R := fitR m hm
  set lo := fitLo m hm
  set M := R * (q + 1) with hM
  have hMpos : 0 < M := by positivity
  have hγ0 : 0 < γ := C.hγmin.trans_le hγ
  have hlo0 : lo / (q + 1) = 0 := Nat.div_eq_of_lt hlo
  set γb : ℚ := γ * (2 * m : ℕ) / M with hγb_def
  have hMq : (0 : ℚ) < M := by exact_mod_cast hMpos
  have hRq : (0 : ℚ) < R := by exact_mod_cast hR0
  have hγb0 : 0 < γb := by
    have : (0 : ℚ) < (2 * m : ℕ) := by
      have := C.H_pos; have := C.hX₀
      exact_mod_cast (show 0 < 2 * m by nlinarith)
    positivity
  have hγb2 : γb ≤ 1 / 2 := by
    rw [hγb_def, div_le_iff₀ hMq]
    have : ((2 * m : ℕ) : ℚ) ≤ M := by exact_mod_cast hb.1
    nlinarith
  have hγbmin : C.γmin * (1 - 1 / C.Rlo) ≤ γb := by
    have hRlo : (C.Rlo : ℚ) ≤ R := by exact_mod_cast hRge
    have hRlo0 : (0 : ℚ) < C.Rlo := by exact_mod_cast C.hRlo0
    have h1 : 1 - 1 / (C.Rlo : ℚ) ≤ 1 - 1 / R := by
      have := one_div_le_one_div_of_le hRlo0 hRlo; linarith
    have h0 : 0 ≤ 1 - 1 / (C.Rlo : ℚ) := by
      rw [sub_nonneg, div_le_one hRlo0]; exact_mod_cast C.hRlo0
    -- `2m / M ≥ 1 - 1/R`
    have h2 : (1 - 1 / R : ℚ) ≤ ((2 * m : ℕ) : ℚ) / M := by
      rw [le_div_iff₀ hMq]
      have hMc : (M : ℚ) = R * (q + 1) := by rw [hM]; push_cast; ring
      have l : (R : ℚ) * (q + 1) < 2 * m + (q + 1) := by
        rw [← hMc]; exact_mod_cast hb.2
      have e : (1 - 1 / (R : ℚ)) * ((R : ℚ) * (q + 1)) = R * (q + 1) - (q + 1) := by
        rw [sub_mul, one_mul, ← mul_assoc, one_div_mul_cancel hRq.ne', one_mul]
      rw [hMc, e]; push_cast; linarith
    calc C.γmin * (1 - 1 / C.Rlo) ≤ γ * (1 - 1 / R) := mul_le_mul hγ h1 h0 hγ0.le
      _ ≤ γ * (((2 * m : ℕ) : ℚ) / M) := mul_le_mul_of_nonneg_left h2 hγ0.le
      _ = γb := by rw [hγb_def]; ring
  have hsg : (2 : ℚ) / R ≤ 2 / C.Rlo := by
    have : (C.Rlo : ℚ) ≤ R := by exact_mod_cast hRge
    have : (0 : ℚ) < C.Rlo := by exact_mod_cast C.hRlo0
    gcongr
  have H : RatCond C.P C.βu C.T R C.ε (γb - 2 / R) γb C.p₀ C.κ :=
    ⟨C.hβu, C.hβu2, C.hT, C.cond.toDamped C.hε (C.P.B_nonneg _) hγbmin hγb2 hsg
      (C.P.Q_nonneg C.hβu _ _) (C.P.Q_anti C.hβu C.hRlo0 hRge _) (C.P.Δ_anti C.hRlo0 hRge _)
      (C.P.dl_anti C.hRlo0 hRge _)⟩
  set F := ⌊(γ : ℝ) * ↑(2 * m)⌋₊ with hF
  have hFq : F = ⌊γ * ((2 * m : ℕ) : ℚ)⌋₊ := floor_rat_real_mul_nat γ (2 * m) hγ0.le
  have hFn : F ≤ 2 * m := by
    rw [hFq]
    refine Nat.floor_le_of_le ?_
    have : γ * ((2 * m : ℕ) : ℚ) ≤ (1 / 2) * ((2 * m : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_right hγ2 (Nat.cast_nonneg _)
    linarith [show (0 : ℚ) ≤ ((2 * m : ℕ) : ℚ) from Nat.cast_nonneg _]
  set hr := (lo + F) / (q + 1) with hhr
  refine sepNet_window_isSeparator C.P (fitQ_spec m hm).2.1 (fitQ_ne m hm) (fitR_le_pow m hm) hR0
    C.hl (fun t ↦ hRle.trans (C.ha t)) C.hε H (by rw [hlo0]; omega) hn ?_ (h := hr) ?_ ?_ ?_
  · have e : γb * (M : ℚ) = γ * ((2 * m : ℕ) : ℚ) := by rw [hγb_def]; field_simp
    have e' : (γb : ℝ) * ((M : ℕ) : ℝ) = (γ : ℝ) * ((2 * m : ℕ) : ℝ) := by exact_mod_cast e
    exact e'.symm.le
  · -- `(γb − 2/R) R + 1 = γ 2m / (q+1) − 1 ≤ hr`
    rw [hlo0]
    have e : (γb - 2 / R) * R = γ * (2 * m : ℕ) / (q + 1) - 2 := by
      rw [hγb_def, hM]; push_cast; field_simp
    rw [e]
    have hq : (0 : ℚ) < q + 1 := by positivity
    have hdiv : lo + F < (hr + 1) * (q + 1) := by
      rw [hhr, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ (by omega)
    have hfl : γ * ((2 * m : ℕ) : ℚ) < F + 1 := by rw [hFq]; exact Nat.lt_floor_add_one _
    have : ((lo + F + 1 : ℕ) : ℚ) ≤ ((hr + 1) * (q + 1) : ℕ) := by exact_mod_cast hdiv
    push_cast at this
    have key : γ * ((2 * m : ℕ) : ℚ) / (q + 1) ≤ hr + 1 := by
      rw [div_le_iff₀ hq]
      nlinarith [show (0 : ℚ) ≤ lo from Nat.cast_nonneg _]
    push_cast at key ⊢
    linarith
  · rw [hhr]
    refine Nat.div_le_of_le_mul ?_
    have : lo + F ≤ M := by omega
    rw [hM] at this; linarith [Nat.mul_comm (q + 1) R]
  · rw [hhr]; exact Nat.mul_div_le _ _

end SepCfg

end LPS

end
