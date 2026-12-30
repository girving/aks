module
/-
  # A Halver Family from LPS Graphs

  `LPS.halvers800`: an `ε`-halver family for `ε = 1 / 800` with depth `686`, on every even number of
  wires `2 m`.

  - For `m ≥ 113 * 57 * 8192` it is the block halver on the LPS graph with `p = 113` and `q + 1`
    vertices, cut down to `2 m` wires (`halver_window_isEpsilonHalver`). The prime `q ≡ 1 (mod 4)`
    is the least one above `x = m / (57 * 8192)` with `4 q ≤ 5 x`, which exists by
    `PrimeGap.exists_prime_one_mod_four_5_4` (from GRH for large `x`). The run length is
    `J = ⌈m / (57 (q + 1))⌉`, which lands in `[6000, 8192]`, and the window drops fewer than
    `57 (q + 1)` wires on each side, so fewer than `57` pad rows.
  - Below that it is bitonic sort on fewer than `2^27` wires, of depth at most `378`.

  `LPS.halversAt ε`: the halver family for any `ε > 0`, `halvers800` when `ε ≥ 1 / 800` and the
  MGG family `halvers ε` below. Its depth is antitone in `ε` (`halversAt_depth_antitone`).
-/

public import AKS.Halver.LPS
public import AKS.Halver.General
public import AKS.Halver.Sorts
public import AKS.Bitonic.Shrink
public import AKS.PrimeGap.Ratios

@[expose] public section

namespace LPS

/-- `57 * 8192`: half the wires of a block halver with run length `8192` on one column. -/
abbrev colHalf : ℕ := 466944

theorem colHalf_eq : colHalf = 57 * 8192 := rfl

theorem le_div_colHalf {m : ℕ} (hm : 113 * colHalf ≤ m) : 43 ≤ m / colHalf :=
  (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)

/-- The column count minus one: the least prime `q ≡ 1 (mod 4)` above `m / colHalf` with
    `4 q ≤ 5 (m / colHalf)`. -/
def fitQ (m : ℕ) (hm : 113 * colHalf ≤ m) : ℕ :=
  Nat.find (PrimeGap.exists_prime_one_mod_four_5_4 (le_div_colHalf hm))

theorem fitQ_spec (m : ℕ) (hm : 113 * colHalf ≤ m) :
    (fitQ m hm).Prime ∧ fitQ m hm % 4 = 1 ∧ m / colHalf < fitQ m hm ∧
      4 * fitQ m hm ≤ 5 * (m / colHalf) :=
  Nat.find_spec (PrimeGap.exists_prime_one_mod_four_5_4 (le_div_colHalf hm))

theorem le_div_colHalf' {m : ℕ} (hm : 113 * colHalf ≤ m) : 113 ≤ m / colHalf :=
  (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)

theorem fitQ_ne (m : ℕ) (hm : 113 * colHalf ≤ m) : 113 ≠ fitQ m hm := by
  have h := (fitQ_spec m hm).2.2.1
  have := le_div_colHalf' hm
  omega

/-- The run length `⌈m / (57 (q + 1))⌉`. -/
def fitJ (m : ℕ) (hm : 113 * colHalf ≤ m) : ℕ :=
  (m + 57 * (fitQ m hm + 1) - 1) / (57 * (fitQ m hm + 1))

/-- The wires dropped on each side. -/
def fitLo (m : ℕ) (hm : 113 * colHalf ≤ m) : ℕ :=
  57 * (fitQ m hm + 1) * fitJ m hm - m

/-- The bounds on `fitJ`, in terms of `K = 57 (q + 1)`. -/
theorem fitJ_bounds (m : ℕ) (hm : 113 * colHalf ≤ m) :
    m ≤ 57 * (fitQ m hm + 1) * fitJ m hm ∧
      57 * (fitQ m hm + 1) * fitJ m hm < m + 57 * (fitQ m hm + 1) := by
  set K := 57 * (fitQ m hm + 1)
  have hK : 0 < K := by positivity
  have e := Nat.div_add_mod (m + K - 1) K
  have r := Nat.mod_lt (m + K - 1) hK
  change m ≤ K * ((m + K - 1) / K) ∧ K * ((m + K - 1) / K) < m + K
  omega

theorem fitJ_le (m : ℕ) (hm : 113 * colHalf ≤ m) : fitJ m hm ≤ 2 ^ 13 := by
  have hq := (fitQ_spec m hm).2.2.1
  have hx := Nat.lt_div_mul_add (a := m) (show 0 < colHalf by norm_num)
  obtain ⟨-, b2⟩ := fitJ_bounds m hm
  by_contra h
  have h' : 8193 ≤ fitJ m hm := by omega
  have := Nat.mul_le_mul_left (57 * (fitQ m hm + 1)) h'
  have hq' : m / colHalf + 1 ≤ fitQ m hm := hq
  have := Nat.mul_le_mul_right colHalf hq'
  rw [colHalf_eq] at *
  omega

theorem fitJ_ge (m : ℕ) (hm : 113 * colHalf ≤ m) : 6000 ≤ fitJ m hm := by
  have hq := (fitQ_spec m hm).2.2.2
  have hx := Nat.div_mul_le_self m colHalf
  have h113 := le_div_colHalf' hm
  obtain ⟨b1, -⟩ := fitJ_bounds m hm
  by_contra h
  have h' : fitJ m hm ≤ 5999 := by omega
  have := Nat.mul_le_mul_left (57 * (fitQ m hm + 1)) h'
  rw [colHalf_eq] at *
  omega

theorem fitLo_add (m : ℕ) (hm : 113 * colHalf ≤ m) :
    fitLo m hm + 2 * m + fitLo m hm = (113 + 1) * fitJ m hm * (fitQ m hm + 1) := by
  obtain ⟨b1, -⟩ := fitJ_bounds m hm
  have e : (113 + 1) * fitJ m hm * (fitQ m hm + 1) = 2 * (57 * (fitQ m hm + 1) * fitJ m hm) := by
    ring
  rw [e]; unfold fitLo; omega

theorem fitLo_rows (m : ℕ) (hm : 113 * colHalf ≤ m) : fitLo m hm / (fitQ m hm + 1) ≤ 56 := by
  obtain ⟨-, b2⟩ := fitJ_bounds m hm
  have : fitLo m hm < 57 * (fitQ m hm + 1) := by unfold fitLo; omega
  have := (Nat.div_lt_iff_lt_mul (show 0 < fitQ m hm + 1 by omega)).mpr
    (show fitLo m hm < 57 * (fitQ m hm + 1) from this)
  omega

/-- The LPS halver cut down to `2 m` wires, for `m ≥ 113 * colHalf`. -/
def fitHalver (m : ℕ) (hm : 113 * colHalf ≤ m) : ComparatorNetwork (2 * m) :=
  haveI : Fact (fitQ m hm).Prime := ⟨(fitQ_spec m hm).1⟩
  (halver prime_113 (by norm_num) (fitQ_ne m hm) (fitJ m hm) 13 7 4 (by norm_num)
    (fitJ_le m hm)).window (fitLo m hm) (2 * m)

theorem params_pad_ok {J A : ℕ} (hJ : 6000 ≤ J) (hA : A ≤ 56) :
    (4 * (113 : ℕ) / ((113 : ℕ) + 1) ^ 2 : ℚ) ^ 4 +
      4 * (1 / 800) * (4 : ℕ) * ((113 : ℕ) + 2) / (((113 : ℕ) + 1) * J) +
      8 * (1 / 800) * (A + 1) / (((113 : ℕ) + 1) * J) ≤ 4 * (1 / 800) ^ 2 := by
  have h : (6000 : ℚ) ≤ J := by exact_mod_cast hJ
  have hA' : (A : ℚ) ≤ 56 := by exact_mod_cast hA
  have m1 : (4 * (1 / 800) * (4 : ℕ) * ((113 : ℕ) + 2) / (((113 : ℕ) + 1) * J) : ℚ) ≤
      4 * (1 / 800) * (4 : ℕ) * ((113 : ℕ) + 2) / (((113 : ℕ) + 1) * 6000) := by gcongr
  have m2 : (8 * (1 / 800) * (A + 1) / (((113 : ℕ) + 1) * J) : ℚ) ≤
      8 * (1 / 800) * (56 + 1) / (((113 : ℕ) + 1) * 6000) := by gcongr
  refine (add_le_add (add_le_add le_rfl m1) m2).trans ?_
  norm_num

theorem fitHalver_isEpsilonHalver (m : ℕ) (hm : 113 * colHalf ≤ m) :
    IsEpsilonHalver (fitHalver m hm) ((1 / 800 : ℚ) : ℝ) := by
  have : Fact (fitQ m hm).Prime := ⟨(fitQ_spec m hm).1⟩
  have hJ := fitJ_ge m hm
  exact halver_window_isEpsilonHalver prime_113 (by norm_num) (fitQ_spec m hm).2.1 (fitQ_ne m hm)
    (by omega) _ _ (by norm_num) (by norm_num) (by have := fitLo_rows m hm; nlinarith)
    (params_pad_ok hJ (fitLo_rows m hm)) (fitLo_add m hm)

theorem fitHalver_depth_le (m : ℕ) (hm : 113 * colHalf ≤ m) : (fitHalver m hm).depth ≤ 686 := by
  have : Fact (fitQ m hm).Prime := ⟨(fitQ_spec m hm).1⟩
  exact (window_depth_le (by have := fitLo_add m hm; omega) _).trans
    (halver_800_depth_le (fitQ_ne m hm) (fitJ_le m hm))

/-- Bitonic sort on fewer than `2^27` wires has depth at most `378`. -/
theorem bitonic_depth_small {m : ℕ} (hm : m < 113 * colHalf) :
    (bitonicNetwork (2 * m)).depth ≤ 686 := by
  have hk : Nat.clog 2 (2 * m) ≤ 27 := Nat.clog_le_of_le_pow (by rw [colHalf_eq] at hm; omega)
  refine (bitonicNetwork_depth_le_triangle _).trans ((Nat.div_le_div_right
    (Nat.mul_le_mul hk (Nat.succ_le_succ hk))).trans (by norm_num))

/-- An `ε`-halver family for `ε = 1 / 800` with depth `686`, from LPS graphs. -/
def halvers800 : HalverFamily (1 / 800) where
  depth := 686
  net m := if hm : 113 * colHalf ≤ m then fitHalver m hm else bitonicNetwork (2 * m)
  isHalver m := by
    by_cases hm : 113 * colHalf ≤ m
    · rw [dite_eq_left hm]; exact fitHalver_isEpsilonHalver m hm
    · rw [dite_eq_right hm]
      exact ComparatorNetwork.Sorts.isEpsilonHalver (bitonicNetwork_sorts _) (by norm_num)
  depth_le m := by
    by_cases hm : 113 * colHalf ≤ m
    · rw [dite_eq_left hm]; exact fitHalver_depth_le m hm
    · rw [dite_eq_right hm]; exact bitonic_depth_small (by omega)

/-- A halver family is a halver family for any larger `ε`. -/
def _root_.HalverFamily.mono {ε₁ ε₂ : ℚ} (f : HalverFamily ε₁) (h : ε₁ ≤ ε₂) : HalverFamily ε₂ where
  depth := f.depth
  net := f.net
  isHalver m := (f.isHalver m).mono (by exact_mod_cast h)
  depth_le := f.depth_le

/-- Halvers for any `ε > 0`: the LPS family `halvers800` when `ε ≥ 1 / 800`, the MGG family below. -/
def halversAt (ε : ℚ) (hε : 0 < ε) : HalverFamily ε :=
  if h : 1 / 800 ≤ ε then halvers800.mono h
  else { (halvers ε hε) with
    depth := max 686 (halvers ε hε).depth
    depth_le := fun m ↦ ((halvers ε hε).depth_le m).trans (le_max_right _ _) }

theorem halversAt_depth (ε : ℚ) (hε : 0 < ε) :
    (halversAt ε hε).depth = if 1 / 800 ≤ ε then 686 else max 686 (halvers ε hε).depth := by
  unfold halversAt
  by_cases h : 1 / 800 ≤ ε
  · rw [dite_eq_left h, ite_eq_left h]; rfl
  · rw [dite_eq_right h, ite_eq_right h]

theorem halversAt_depth_antitone {ε₁ ε₂ : ℚ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (h : ε₁ ≤ ε₂) :
    (halversAt ε₂ hε₂).depth ≤ (halversAt ε₁ hε₁).depth := by
  rw [halversAt_depth, halversAt_depth]
  by_cases h₂ : 1 / 800 ≤ ε₂ <;> by_cases h₁ : 1 / 800 ≤ ε₁
  · simp only [ite_eq_left h₂, ite_eq_left h₁, le_refl]
  · simp only [ite_eq_left h₂, ite_eq_right h₁]; exact le_max_left _ _
  · exact absurd (h₁.trans h) h₂
  · simp only [ite_eq_right h₂, ite_eq_right h₁]
    exact max_le_max le_rfl (halverDepth_antitone hε₁ hε₂ h)

end LPS

end
