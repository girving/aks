module
/-
  # Halver Families from LPS Graphs

  `LPS.FitCfg`: parameters for an `ε`-halver family on every even number of wires `2 m`, built
  from the LPS block halver (`halver_window_isEpsilonHalver`) with degree `p + 1`, `T` merge
  rounds, run lengths `J ≤ 2^a` and `p + 1 ≤ 2^l` runs per block. `FitCfg.family` has depth
  `(a + l)(a + l + 1)/2 + T (l a + l (l + 1)/2)`, independent of `m`.

  - For `m ≥ X₀ · h · 2^a` (`h = (p + 1)/2`) the column count is `q + 1`, where `q ≡ 5 (mod 8)`
    is the least prime above `x = m / (h · 2^a)` with `64 q ≤ 65 x`, which exists by
    `PrimeGap.exists_prime_five_mod_eight_nat` (from GRH for large `x`). The run length is
    `J = ⌈m / (h (q + 1))⌉ ∈ [Jlo, 2^a]`, and the window drops fewer than `h (q + 1)` wires on
    each side, so fewer than `h` pad rows.
  - Below that it is bitonic sort on fewer than `2^c` wires, of depth `c (c + 1) / 2`.

  `LPS.cfg800` (`p = 113`, `T = 4`, depth `686`) and `LPS.cfg2025` (`p = 509`, `T = 3`,
  depth `789`) are the two configurations used. `LPS.halversAt ε` picks the shallowest one
  whose `ε` is at most the requested one, and the MGG family `halvers ε` below `1/2025`. Its
  depth is antitone in `ε` (`halversAt_depth_antitone`).
-/

public import AKS.Halver.LPS
public import AKS.Halver.General
public import AKS.Halver.Sorts
public import AKS.Bitonic.Shrink
public import AKS.PrimeGap.GapGRH

@[expose] public section

namespace LPS

/-- Parameters of an LPS halver family. -/
structure FitCfg where
  /-- The LPS prime: the graph has degree `p + 1`. -/
  p : ℕ
  /-- Merge rounds. -/
  T : ℕ
  /-- Run lengths are at most `2^a`. -/
  a : ℕ
  /-- At most `2^l` runs per block. -/
  l : ℕ
  /-- Least run length that occurs. -/
  Jlo : ℕ
  /-- Least `x = m / (h · 2^a)` for which the LPS halver is used. -/
  X₀ : ℕ
  /-- Below the threshold, bitonic sort on fewer than `2^c` wires. -/
  c : ℕ
  /-- The halver error. -/
  ε : ℚ
  hp : p.Prime
  hp4 : p % 4 = 1
  hl : p + 1 ≤ 2 ^ l
  hX₀ : 7362 ≤ X₀
  hpX : p < X₀
  hJlo : 0 < Jlo
  /-- The `65/64` prime gap keeps `J ≥ Jlo`. -/
  hJ : Jlo * (65 * X₀ + 64) ≤ 64 * X₀ * 2 ^ a
  hε : 0 < ε
  hε2 : ε ≤ 1 / 2
  /-- The block-halver condition at `J = Jlo` with `h − 1` pad rows. -/
  hpar : (4 * p / (p + 1) ^ 2 : ℚ) ^ T + 4 * ε * T * (p + 2) / ((p + 1) * Jlo) +
    8 * ε * ((p + 1) / 2 : ℕ) / ((p + 1) * Jlo) ≤ 4 * ε ^ 2
  hc : 2 * (X₀ * ((p + 1) / 2 * 2 ^ a)) ≤ 2 ^ c
  hcD : c * (c + 1) / 2 ≤ (a + l) * (a + l + 1) / 2 + T * (l * a + l * (l + 1) / 2)

namespace FitCfg

variable (C : FitCfg)

/-- Half the degree. -/
abbrev h : ℕ := (C.p + 1) / 2

/-- Wires per column of a block halver with run length `2^a`, halved. -/
abbrev colHalf : ℕ := C.h * 2 ^ C.a

/-- The family's depth. -/
def depth : ℕ := (C.a + C.l) * (C.a + C.l + 1) / 2 + C.T * (C.l * C.a + C.l * (C.l + 1) / 2)

theorem two_h : 2 * C.h = C.p + 1 := by
  have := C.hp4; unfold h; omega

theorem h_pos : 0 < C.h := by have := C.hp.two_le; unfold h; omega

theorem colHalf_pos : 0 < C.colHalf := Nat.mul_pos C.h_pos (by positivity)

variable {C}

theorem le_div_colHalf {m : ℕ} (hm : C.X₀ * C.colHalf ≤ m) : C.X₀ ≤ m / C.colHalf :=
  (Nat.le_div_iff_mul_le C.colHalf_pos).mpr hm

theorem le_div_colHalf' {m : ℕ} (hm : C.X₀ * C.colHalf ≤ m) : 7362 ≤ m / C.colHalf :=
  C.hX₀.trans (le_div_colHalf hm)

/-- The column count minus one: the least prime `q ≡ 5 (mod 8)` above `m / colHalf` with
    `64 q ≤ 65 (m / colHalf)`. -/
def fitQ (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) : ℕ :=
  PrimeGap.nextPrime (m / C.colHalf) (le_div_colHalf' hm)

theorem fitQ_spec (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) :
    (fitQ m hm).Prime ∧ fitQ m hm % 4 = 1 ∧ m / C.colHalf < fitQ m hm ∧
      64 * fitQ m hm ≤ 65 * (m / C.colHalf) := by
  have h := PrimeGap.nextPrime_spec (m / C.colHalf) (le_div_colHalf' hm)
  exact ⟨h.1, by unfold fitQ; omega, h.2.2⟩

theorem fitQ_ne (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) : C.p ≠ fitQ m hm := by
  have h := (fitQ_spec m hm).2.2.1
  have := le_div_colHalf hm
  have := C.hpX
  omega

/-- The run length `⌈m / (h (q + 1))⌉`. -/
def fitJ (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) : ℕ :=
  (m + C.h * (fitQ m hm + 1) - 1) / (C.h * (fitQ m hm + 1))

/-- The wires dropped on each side. -/
def fitLo (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) : ℕ :=
  C.h * (fitQ m hm + 1) * fitJ m hm - m

theorem fitJ_bounds (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) :
    m ≤ C.h * (fitQ m hm + 1) * fitJ m hm ∧
      C.h * (fitQ m hm + 1) * fitJ m hm < m + C.h * (fitQ m hm + 1) := by
  set K := C.h * (fitQ m hm + 1)
  have hK : 0 < K := Nat.mul_pos C.h_pos (by omega)
  have e := Nat.div_add_mod (m + K - 1) K
  have r := Nat.mod_lt (m + K - 1) hK
  change m ≤ K * ((m + K - 1) / K) ∧ K * ((m + K - 1) / K) < m + K
  omega

theorem fitJ_le (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) : fitJ m hm ≤ 2 ^ C.a := by
  have hq := (fitQ_spec m hm).2.2.1
  have hx := Nat.lt_div_mul_add (a := m) C.colHalf_pos
  obtain ⟨-, b2⟩ := fitJ_bounds m hm
  by_contra hJ; push Not at hJ
  set q := fitQ m hm
  set J := fitJ m hm
  set x := m / C.colHalf
  have h1 : C.h * (q + 1) * (2 ^ C.a + 1) ≤ C.h * (q + 1) * J := Nat.mul_le_mul_left _ hJ
  have h2 : C.h * (x + 1) * 2 ^ C.a ≤ C.h * (q + 1) * 2 ^ C.a :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h3 : x * C.colHalf + C.colHalf = C.h * (x + 1) * 2 ^ C.a := by unfold colHalf; ring
  nlinarith

theorem fitJ_ge (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) : C.Jlo ≤ fitJ m hm := by
  have hq := (fitQ_spec m hm).2.2.2
  have hxm := Nat.div_mul_le_self m C.colHalf
  have hX := le_div_colHalf hm
  obtain ⟨b1, -⟩ := fitJ_bounds m hm
  set q := fitQ m hm
  set J := fitJ m hm
  set x := m / C.colHalf
  have hh := C.h_pos
  -- `x · 2^a ≤ J (q + 1)`
  have k1 : x * 2 ^ C.a ≤ J * (q + 1) := by
    have : C.h * (x * 2 ^ C.a) ≤ C.h * (J * (q + 1)) := by
      have e : x * C.colHalf = C.h * (x * 2 ^ C.a) := by unfold colHalf; ring
      nlinarith
    exact Nat.le_of_mul_le_mul_left this hh
  -- `Jlo (65 x + 64) ≤ 64 x 2^a`, from the same at `X₀` and `65 Jlo ≤ 64 · 2^a`
  have hJ := C.hJ
  have k2 : 65 * C.Jlo ≤ 64 * 2 ^ C.a := by
    by_contra h'; push Not at h'
    have := C.hX₀
    nlinarith
  have k3 : C.Jlo * (65 * x + 64) ≤ 64 * x * 2 ^ C.a := by
    obtain ⟨d, hd⟩ : ∃ d, x = C.X₀ + d := ⟨x - C.X₀, by omega⟩
    rw [hd]
    nlinarith
  by_contra hlt; push Not at hlt
  have k4 : 64 * (J * (q + 1)) ≤ (C.Jlo - 1) * (65 * x + 64) := by
    have : 64 * (q + 1) ≤ 65 * x + 64 := by omega
    calc 64 * (J * (q + 1)) = J * (64 * (q + 1)) := by ring
      _ ≤ (C.Jlo - 1) * (65 * x + 64) := Nat.mul_le_mul (by omega) this
  have k5 : (C.Jlo - 1) * (65 * x + 64) + (65 * x + 64) = C.Jlo * (65 * x + 64) := by
    have := C.hJlo
    obtain ⟨j, hj⟩ : ∃ j, C.Jlo = j + 1 := ⟨C.Jlo - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel]; ring
  nlinarith

theorem fitLo_add (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) :
    fitLo m hm + 2 * m + fitLo m hm = (C.p + 1) * fitJ m hm * (fitQ m hm + 1) := by
  obtain ⟨b1, -⟩ := fitJ_bounds m hm
  have e : (C.p + 1) * fitJ m hm * (fitQ m hm + 1) =
      2 * (C.h * (fitQ m hm + 1) * fitJ m hm) := by
    rw [← C.two_h]; ring
  rw [e]; unfold fitLo
  generalize C.h * (fitQ m hm + 1) * fitJ m hm = t at b1 ⊢
  omega

theorem fitLo_rows (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) :
    fitLo m hm / (fitQ m hm + 1) + 1 ≤ C.h := by
  obtain ⟨-, b2⟩ := fitJ_bounds m hm
  have : fitLo m hm < C.h * (fitQ m hm + 1) := by
    unfold fitLo
    generalize C.h * (fitQ m hm + 1) * fitJ m hm = t at b2 ⊢
    have := Nat.mul_pos C.h_pos (show 0 < fitQ m hm + 1 by omega)
    omega
  have := (Nat.div_lt_iff_lt_mul (show 0 < fitQ m hm + 1 by omega)).mpr this
  omega

/-- The LPS halver cut down to `2 m` wires. -/
def fitHalver (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) : ComparatorNetwork (2 * m) :=
  haveI : Fact (fitQ m hm).Prime := ⟨(fitQ_spec m hm).1⟩
  (halver C.hp C.hp4 (fitQ_ne m hm) (fitJ m hm) C.a C.l C.T C.hl (fitJ_le m hm)).window
    (fitLo m hm) (2 * m)

/-- `hpar` at `Jlo` gives the condition at any `J ≥ Jlo` with at most `h − 1` pad rows. -/
theorem params_pad_ok {J A : ℕ} (hJ : C.Jlo ≤ J) (hA : A + 1 ≤ C.h) :
    (4 * C.p / (C.p + 1) ^ 2 : ℚ) ^ C.T + 4 * C.ε * C.T * (C.p + 2) / ((C.p + 1) * J) +
      8 * C.ε * ((A : ℕ) + 1) / ((C.p + 1) * J) ≤ 4 * C.ε ^ 2 := by
  have hε := C.hε.le
  have hJ0 : (0 : ℚ) < C.Jlo := by exact_mod_cast C.hJlo
  have h : (C.Jlo : ℚ) ≤ J := by exact_mod_cast hJ
  have hA' : (A : ℚ) + 1 ≤ (C.h : ℕ) := by exact_mod_cast hA
  have m1 : (4 * C.ε * C.T * (C.p + 2) / ((C.p + 1) * J) : ℚ) ≤
      4 * C.ε * C.T * (C.p + 2) / ((C.p + 1) * C.Jlo) := by gcongr
  have m2 : (8 * C.ε * ((A : ℕ) + 1) / ((C.p + 1) * J) : ℚ) ≤
      8 * C.ε * ((C.p + 1) / 2 : ℕ) / ((C.p + 1) * C.Jlo) := by
    gcongr
  exact (add_le_add (add_le_add le_rfl m1) m2).trans C.hpar

theorem fitHalver_isEpsilonHalver (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) :
    IsEpsilonHalver (fitHalver m hm) (C.ε : ℝ) := by
  have : Fact (fitQ m hm).Prime := ⟨(fitQ_spec m hm).1⟩
  have hJ := fitJ_ge m hm
  have hr := fitLo_rows m hm
  have hJ0 := C.hJlo
  exact halver_window_isEpsilonHalver C.hp C.hp4 (fitQ_spec m hm).2.1 (fitQ_ne m hm)
    (by omega) _ _ C.hε C.hε2
    (by have := C.two_h; nlinarith)
    (params_pad_ok hJ hr) (fitLo_add m hm)

theorem fitHalver_depth_le (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) :
    (fitHalver m hm).depth ≤ C.depth := by
  have : Fact (fitQ m hm).Prime := ⟨(fitQ_spec m hm).1⟩
  exact (window_depth_le (by have := fitLo_add m hm; omega) _).trans
    (halver_depth_le _ _ _ _ _ _ _ _ _)

theorem bitonic_depth_small {m : ℕ} (hm : m < C.X₀ * C.colHalf) :
    (bitonicNetwork (2 * m)).depth ≤ C.depth := by
  have hk : Nat.clog 2 (2 * m) ≤ C.c :=
    Nat.clog_le_of_le_pow (by
      have h1 := C.hc
      have h2 : C.colHalf = (C.p + 1) / 2 * 2 ^ C.a := rfl
      rw [← h2] at h1
      omega)
  exact (bitonicNetwork_depth_le_triangle _).trans ((Nat.div_le_div_right
    (Nat.mul_le_mul hk (Nat.succ_le_succ hk))).trans C.hcD)

variable (C)

/-- The `ε`-halver family of a configuration. -/
def family : HalverFamily C.ε where
  depth := C.depth
  net m := if hm : C.X₀ * C.colHalf ≤ m then fitHalver m hm else bitonicNetwork (2 * m)
  isHalver m := by
    by_cases hm : C.X₀ * C.colHalf ≤ m
    · rw [dite_eq_left hm]; exact fitHalver_isEpsilonHalver m hm
    · rw [dite_eq_right hm]
      exact ComparatorNetwork.Sorts.isEpsilonHalver (bitonicNetwork_sorts _)
        (by exact_mod_cast C.hε.le)
  depth_le m := by
    by_cases hm : C.X₀ * C.colHalf ≤ m
    · rw [dite_eq_left hm]; exact fitHalver_depth_le m hm
    · rw [dite_eq_right hm]; exact bitonic_depth_small (by omega)

end FitCfg

/-! **Configurations** -/

/-- `ε = 1/800`: `p = 113`, `4` rounds, `J ∈ [6000, 2^13]`, depth `686`. -/
def cfg800 : FitCfg where
  p := 113
  T := 4
  a := 13
  l := 7
  Jlo := 6000
  X₀ := 7362
  c := 33
  ε := 1 / 800
  hp := by norm_num
  hp4 := by norm_num
  hl := by norm_num
  hX₀ := le_rfl
  hpX := by norm_num
  hJlo := by norm_num
  hJ := by norm_num
  hε := by norm_num
  hε2 := by norm_num
  hpar := by norm_num
  hc := by norm_num
  hcD := by norm_num

/-- `ε = 1/2025`: `p = 509`, `3` rounds, `J ∈ [16000, 2^14]`, depth `789`. -/
def cfg2025 : FitCfg where
  p := 509
  T := 3
  a := 14
  l := 9
  Jlo := 16000
  X₀ := 7362
  c := 36
  ε := 1 / 2025
  hp := by norm_num
  hp4 := by norm_num
  hl := by norm_num
  hX₀ := le_rfl
  hpX := by norm_num
  hJlo := by norm_num
  hJ := by norm_num
  hε := by norm_num
  hε2 := by norm_num
  hpar := by norm_num
  hc := by norm_num
  hcD := by norm_num

theorem cfg800_depth : cfg800.depth = 686 := by decide +kernel

theorem cfg2025_depth : cfg2025.depth = 789 := by decide +kernel

/-- A halver family is a halver family for any larger `ε`. -/
def _root_.HalverFamily.mono {ε₁ ε₂ : ℚ} (f : HalverFamily ε₁) (h : ε₁ ≤ ε₂) : HalverFamily ε₂ where
  depth := f.depth
  net := f.net
  isHalver m := (f.isHalver m).mono (by exact_mod_cast h)
  depth_le := f.depth_le

/-- The depth of `halversAt ε`. -/
def halversAtDepth (ε : ℚ) (hε : 0 < ε) : ℕ :=
  if 1 / 800 ≤ ε then 686 else if 1 / 2025 ≤ ε then 789 else max 789 (halvers ε hε).depth

/-- Halvers for any `ε > 0`: LPS families for `ε ≥ 1/2025`, the MGG family below. -/
def halversAt (ε : ℚ) (hε : 0 < ε) : HalverFamily ε :=
  if h : 1 / 800 ≤ ε then
    { (cfg800.family.mono h) with
      depth := 686
      depth_le := fun m ↦ (cfg800.family.depth_le m).trans cfg800_depth.le }
  else if h' : 1 / 2025 ≤ ε then
    { (cfg2025.family.mono h') with
      depth := 789
      depth_le := fun m ↦ (cfg2025.family.depth_le m).trans cfg2025_depth.le }
  else { (halvers ε hε) with
    depth := max 789 (halvers ε hε).depth
    depth_le := fun m ↦ ((halvers ε hε).depth_le m).trans (le_max_right _ _) }

theorem halversAt_depth (ε : ℚ) (hε : 0 < ε) :
    (halversAt ε hε).depth = halversAtDepth ε hε := by
  unfold halversAt halversAtDepth
  by_cases h : 1 / 800 ≤ ε
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h]
    by_cases h' : 1 / 2025 ≤ ε
    · rw [dite_eq_left h', ite_eq_left h']
    · rw [dite_eq_right h', ite_eq_right h']

theorem halversAt_depth_antitone {ε₁ ε₂ : ℚ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (h : ε₁ ≤ ε₂) :
    (halversAt ε₂ hε₂).depth ≤ (halversAt ε₁ hε₁).depth := by
  rw [halversAt_depth, halversAt_depth]
  unfold halversAtDepth
  by_cases a₂ : 1 / 800 ≤ ε₂ <;> by_cases a₁ : 1 / 800 ≤ ε₁
  · simp only [ite_eq_left a₂, ite_eq_left a₁, le_refl]
  · simp only [ite_eq_left a₂, ite_eq_right a₁]
    by_cases b₁ : 1 / 2025 ≤ ε₁
    · rw [ite_eq_left b₁]; norm_num
    · rw [ite_eq_right b₁]; exact (le_max_left _ _).trans' (by norm_num)
  · exact absurd (a₁.trans h) a₂
  · simp only [ite_eq_right a₂, ite_eq_right a₁]
    by_cases b₂ : 1 / 2025 ≤ ε₂ <;> by_cases b₁ : 1 / 2025 ≤ ε₁
    · rw [ite_eq_left b₂, ite_eq_left b₁]
    · rw [ite_eq_left b₂, ite_eq_right b₁]; exact le_max_left _ _
    · exact absurd (b₁.trans h) b₂
    · rw [ite_eq_right b₂, ite_eq_right b₁]
      exact max_le_max le_rfl (halverDepth_antitone hε₁ hε₂ h)

end LPS

end
