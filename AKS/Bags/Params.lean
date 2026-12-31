module
/-
  # Seiferas Parameters and Capacity

  Parameter structure for the Seiferas (2009) sorting network construction,
  concrete parameter values, capacity/fringe definitions, and `numStages`.

  Key definitions:
  - `Params`: parameter constraints (γ, ε, ν, A)
  - `seiferasParams`: concrete satisfying values
  - `capacity`: parametric bag capacity `2^k · ν^t · A^l`
  - `effectiveGamma`: effective separator fraction per bag
  - `fringe`: fringe size at a given level
  - `numStages`: smallest `t` achieving convergence at level `k - 2`
  - `Params.sa / Params.sb`: rational bound on stages per level, `numStages ≤ (sa/sb)·k − 2`
-/

public import AKS.Sort.Defs
public import AKS.Misc.Log
public import AKS.Separator.BlockFamily

@[expose] public section


/-! **Seiferas Parameters** -/

/-- Seiferas (2009) parameters (Section 5).

    The parameter constraints encode the conditions from Seiferas p.6:
    - `h2εA`: convergence of geometric series `∑(2εA)^{2i}`
    - `hC3`: capacity bound for Clause 3 (`bagCard ≤ capacity`)
    - `hC4_gt1`: stranger decay for j ≥ 2
    - `hC4_eq1`: master constraint for j = 1

    Concrete satisfying values: `A = 10, γ = 1/100, ε = 1/100, ν = 13/20`. -/
structure Params where
  /-- Separator fraction -/
  γ : ℚ
  /-- Separator error -/
  ε : ℚ
  /-- Capacity decay per stage -/
  ν : ℚ
  /-- Capacity growth per level -/
  A : ℚ
  hγ_pos : 0 < γ
  hγ_half : γ ≤ 1 / 2
  hε_pos : 0 < ε
  hε_lt : ε < 1
  hA : 1 < A
  hν_pos : 0 < ν
  hν_lt : ν < 1
  /-- Convergence: `(2εA)² < 1` -/
  h2εA : (2 * ε * A) ^ 2 < 1
  /-- Clause 3 capacity bound. Seiferas (2009, §5) charges a whole item for a bag whose
      children hold odd counts; here an odd child count forces its ancestors to hold at least
      `2^(l+1)` items (conservation), so it only occurs where `cap ≥ 2(2A − 1)`, and costs
      `1/(2A − 1)` of capacity (`Sizes.two_mul_odd_le_capacity`). -/
  hC3 : ν ≥ 4 * γ * A + 1 / (2 * A) + 1 / (2 * A - 1)
  /-- j ≥ 2 stranger decay: `2Aε + 1/A ≤ ν` -/
  hC4_gt1 : 2 * A * ε + 1 / A ≤ ν
  /-- j = 1 master constraint.
      The first four terms match Seiferas (2009) §5. The two extra terms
      (`γ / A` and `1 / (8A³-2A)`) are not in the paper: `γ / A` absorbs
      D-strangers (IH on parent bag at distance 1) and `1 / (8A³-2A)`
      absorbs a ½ parity correction from the conservation split at the
      parent level (geometric series over inactive sub-bag capacities). -/
  hC4_eq1 : 2 * γ * ε * A
           + ε * γ / A + ε / (2 * A)
           + 2 * γ * ε * A / (1 - (2 * ε * A) ^ 2)
           + 1 / (8 * A ^ 3 - 2 * A)
           + γ / A
           + 1 / (8 * A ^ 3 - 2 * A)
           ≤ γ * ν
  /-- Capacity bound: ensures `6A/(4+2γ) ≤ 2^k` for `k ≥ 10`.
      The constant 1024 = 2^10. -/
  hC_bound : 6 * A / (4 + 2 * γ) ≤ 1024
  /-- Leaf-children slack: bags whose children are leaves have capacity at least `ν/γc`
      (`numStages_hfl`), so `(ν − 1/(2A))·ν/γc ≥ 4` absorbs the up to `4` items the leaves
      send back up. Here `γc = max γ (1/A²)` (`Params.γc`). -/
  hleaf : 4 * max γ (1 / A ^ 2) ≤ ν * (ν - 1 / (2 * A))
  /-- Numerator of the stages-per-level ratio `sa / sb ≥ ln(2A) / ln(1/ν)`. -/
  sa : ℕ
  /-- Denominator of the stages-per-level ratio. -/
  sb : ℕ
  hsb : 0 < sb
  /-- The separators applied to each bag: for every `γₑ ≥ γ` a `(γₑ, ε)`-separator. -/
  sep : SepNets γ ε
  /-- `ν^sa · (2A)^sb ≤ 1`, i.e. `sa / sb ≥ log_{1/ν}(2A)`. -/
  hsf : ν ^ sa * (2 * A) ^ sb ≤ 1

/-- Concrete parameters, tuned for depth (`rust/search-damped.rs`, `docs/constants.md`): the
    LPS block separators of `LPS.sepCfg` (depth `903`, `γmin = 1/202`, `ε = 21694/10⁷`), and
    `58/25` stages per level. Seiferas (2009, p.6) uses `γ = 1/100, ε = 1/100, ν = 13/20,
    A = 10`. -/
def seiferasParams : Params where
  γ := 1 / 202
  ε := 21694 / 10000000
  ν := 182 / 625
  A := 35 / 4
  hγ_pos := by decide +kernel
  hγ_half := by decide +kernel
  hε_pos := by decide +kernel
  hε_lt := by decide +kernel
  hA := by decide +kernel
  hν_pos := by decide +kernel
  hν_lt := by decide +kernel
  h2εA := by decide +kernel
  hC3 := by decide +kernel
  hC4_gt1 := by decide +kernel
  hC4_eq1 := by decide +kernel
  hC_bound := by decide +kernel
  hleaf := by decide +kernel
  sa := 58
  sb := 25
  hsb := by decide +kernel
  hsf := by decide +kernel
  sep := LPS.sepCfg.nets

/-! **Capacity** -/

/-- Parametric capacity of a bag (Seiferas 2009, Section 5).
    `capacity p k t l = 2^k · ν^t · A^l`. -/
def capacity (p : Params) (k t l : ℕ) : ℚ :=
  ↑(2 ^ k) * p.ν ^ t * p.A ^ l

/-- `capacity` is strictly positive. -/
theorem capacity_pos (p : Params) (k t l : ℕ) : 0 < capacity p k t l := by
  unfold capacity
  apply mul_pos (mul_pos _ _) _
  · exact_mod_cast Nat.pos_of_ne_zero (by positivity : 2 ^ k ≠ 0)
  · exact pow_pos p.hν_pos t
  · exact pow_pos (by linarith [p.hA]) l

/-! **Effective Gamma** -/

/-- Effective separator fraction for a bag with `C` wires and capacity `cap`.
    When `C > 0`, `γₑ = γ * cap / C ≥ γ` (since `C ≤ cap` by `bagCard_le_capacity`).
    The product `γₑ * C = γ * cap` exactly, resolving the capacity/bagCard boundary mismatch
    in separator filtering (Seiferas 2009, p.7). -/
def effectiveGamma (γ cap : ℚ) (C : ℕ) : ℚ :=
  if C = 0 then γ else γ * cap / ↑C

theorem effectiveGamma_pos {γ cap : ℚ} (hγ : 0 < γ) (hcap : 0 < cap) (C : ℕ) :
    0 < effectiveGamma γ cap C := by
  unfold effectiveGamma; split
  · exact hγ
  · next h => exact div_pos (mul_pos hγ hcap) (Nat.cast_pos.mpr (by omega))

/-- Key property: `γₑ * C = γ * cap` when `C > 0`. -/
theorem effectiveGamma_mul (γ cap : ℚ) {C : ℕ} (hC : C ≠ 0) :
    effectiveGamma γ cap C * ↑C = γ * cap := by
  unfold effectiveGamma; rw [ite_eq_right hC]; field_simp

/-! **Fringe** -/

/-- Fringe size at a given level (Seiferas 2009, Section 3).
    Independent of horizontal bag index `x`.
    - Root (`level = 0`): `f = 0` — no fringe
    - Leaf (`k ≤ level + 1`): `f = s / 2` — everything to parent
    - Interior: `f = ⌊γ · cap⌋₊` where `cap = capacity p k t level` -/
def fringe (p : Params) (k t level : ℕ) (s : ℕ) : ℕ :=
  if level = 0 then 0
  else if k ≤ level + 1 then s / 2
  else ⌊p.γ * capacity p k t level⌋₊

/-! **Convergence and numStages** -/

/-- Convergence threshold `γc = max(γ, 1/A²)`. Running stages until `γc · capacity < 1`
    at the convergence level makes ancestor bags (two or more levels up) empty, since
    `γc · A² ≥ 1`. -/
def Params.γc (p : Params) : ℚ := max p.γ (1 / p.A ^ 2)

theorem Params.γc_pos (p : Params) : 0 < p.γc := lt_max_of_lt_left p.hγ_pos

theorem Params.γ_le_γc (p : Params) : p.γ ≤ p.γc := le_max_left _ _

theorem Params.one_le_γc_A2 (p : Params) : 1 ≤ p.γc * p.A ^ 2 := by
  have hA2 : (0:ℚ) < p.A ^ 2 := by have := p.hA; positivity
  calc (1:ℚ) = 1 / p.A ^ 2 * p.A ^ 2 := (div_mul_cancel₀ 1 hA2.ne').symm
    _ ≤ p.γc * p.A ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hA2.le

/-- `γc · A ≤ ν`: from `hC3` (`γA ≤ ν`) and `hC4_gt1` (`1/A ≤ ν`). -/
theorem Params.γc_A_le (p : Params) : p.γc * p.A ≤ p.ν := by
  have hA : (0:ℚ) < p.A := by linarith [p.hA]
  have h5 : (0:ℚ) ≤ 1 / (2 * p.A) + 1 / (2 * p.A - 1) := by
    have : (0:ℚ) < 2 * p.A - 1 := by linarith [p.hA]
    positivity
  have h2 : (0:ℚ) ≤ 2 * p.A * p.ε := by have := p.hε_pos; positivity
  unfold Params.γc
  rcases max_cases p.γ (1 / p.A ^ 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · nlinarith [p.hC3, p.hγ_pos]
  · have : 1 / p.A ^ 2 * p.A = 1 / p.A := by field_simp
    rw [this]; linarith [p.hC4_gt1]

/-- Convergence: capacity at level `k - 2` eventually drops below `1/γc`. Since `ν < 1`,
    capacity `= 2^k · ν^t · A^(k-2)` decays geometrically to 0. -/
theorem convergence_exists (p : Params) (k : ℕ) :
    ∃ t, p.γc * capacity p k t (k - 2) < 1 := by
  unfold capacity
  have hA_pos : (0:ℚ) < p.A := by linarith [p.hA]
  have h2k : (0:ℚ) < (2 ^ k : ℕ) := Nat.cast_pos.mpr (by positivity)
  set c := p.γc * (↑(2 ^ k) * p.A ^ (k - 2))
  have hc_pos : (0:ℚ) < c := mul_pos p.γc_pos (mul_pos h2k (pow_pos hA_pos _))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hc_pos) p.hν_lt
  refine ⟨n, ?_⟩
  show p.γc * (↑(2 ^ k) * p.ν ^ n * p.A ^ (k - 2)) < 1
  rw [show p.γc * (↑(2 ^ k) * p.ν ^ n * p.A ^ (k - 2)) = c * p.ν ^ n from by ring]
  calc c * p.ν ^ n < c * c⁻¹ := mul_lt_mul_of_pos_left hn hc_pos
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hc_pos)

/-- The number of separator stages to run before finishing.

    The smallest `t` such that `γc · capacity(t, k-2) < 1`, i.e.,
    convergence at the convergence level.
    Kernel-reducible: uses `Rat.ceilLog` (no `Nat.find`), with a decidable
    check for whether `ceilLog` already gives strict inequality. -/
def numStages (p : Params) (k : ℕ) : ℕ :=
  let t := Rat.ceilLog (1 / p.ν) (p.γc * ↑(2 ^ k) * p.A ^ (k - 2))
  if p.γc * capacity p k t (k - 2) < 1 then t else t + 1

/-! **Capacity base condition** -/

/-- `hC_bound` + `10 ≤ k` gives `6A/(4+2γ) ≤ 2^k`. -/
theorem Params.hbase (p : Params) {k : ℕ} (hk : 10 ≤ k) :
    6 * p.A / (4 + 2 * p.γ) ≤ ↑(2 ^ k) :=
  p.hC_bound.trans (by
    have : (1024 : ℚ) = ↑(2 ^ 10 : ℕ) := by norm_num
    rw [this]
    exact_mod_cast Nat.pow_le_pow_right (by omega) hk)

/-! **numStages properties** -/

/-- Convergence at the convergence level `k - 2`, at threshold `γc`. -/
theorem numStages_hconv_clc (p : Params) (k : ℕ) :
    p.γc * capacity p k (numStages p k) (k - 2) < 1 := by
  show p.γc * capacity p k (if p.γc * capacity p k
    (Rat.ceilLog (1 / p.ν) (p.γc * ↑(2 ^ k) * p.A ^ (k - 2))) (k - 2) < 1
    then _ else _) (k - 2) < 1
  set t := Rat.ceilLog (1 / p.ν) (p.γc * ↑(2 ^ k) * p.A ^ (k - 2))
  split
  · assumption
  · -- ¬(γ * cap(t) < 1), i.e., γ * cap(t) ≥ 1
    -- But ceilLog gives (1/ν)^t ≥ x, so γ * cap(t) ≤ 1.
    -- Combined: γ * cap(t) = 1. Then γ * cap(t+1) = ν · γ * cap(t) = ν < 1.
    next h_not_lt =>
    push Not at h_not_lt
    have hbase : (1:ℚ) < 1 / p.ν := by
      rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨p.hν_pos, p.hν_lt⟩
    set x := p.γc * ↑(2 ^ k) * p.A ^ (k - 2)
    have hx_pos : (0:ℚ) < x :=
      mul_pos (mul_pos p.γc_pos (show (0:ℚ) < ↑(2 ^ k) by exact_mod_cast Nat.two_pow_pos k))
        (pow_pos (by linarith [p.hA]) _)
    have h_le : x ≤ (1 / p.ν) ^ t := Rat.ceilLog_le _ _ hbase hx_pos
    have hνt_pos : (0:ℚ) < p.ν ^ t := pow_pos p.hν_pos _
    -- (1/ν)^t = (ν^t)⁻¹
    have h_inv : (1 / p.ν) ^ t = (p.ν ^ t)⁻¹ := by rw [one_div, inv_pow]
    rw [h_inv] at h_le
    -- x * ν^t ≤ 1
    have h_le1 : x * p.ν ^ t ≤ 1 :=
      calc x * p.ν ^ t ≤ (p.ν ^ t)⁻¹ * p.ν ^ t :=
            mul_le_mul_of_nonneg_right h_le hνt_pos.le
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hνt_pos)
    -- γ * cap(t) = x * ν^t, so γ * cap(t) = 1
    have h_cap_eq : p.γc * capacity p k t (k - 2) = x * p.ν ^ t := by
      unfold capacity; ring
    have h_eq1 : x * p.ν ^ t = 1 := le_antisymm h_le1 (by linarith [h_cap_eq])
    -- cap(t+1) = x * ν^(t+1) = ν < 1
    have h_cap_succ : p.γc * capacity p k (t + 1) (k - 2) = x * p.ν ^ (t + 1) := by
      unfold capacity; ring
    rw [h_cap_succ, pow_succ, ← mul_assoc, h_eq1, one_mul]
    exact p.hν_lt

/-- Convergence at the convergence level `k - 2`. -/
theorem numStages_hconv_cl (p : Params) (k : ℕ) :
    p.γ * capacity p k (numStages p k) (k - 2) < 1 :=
  (mul_le_mul_of_nonneg_right p.γ_le_γc (capacity_pos _ _ _ _).le).trans_lt
    (numStages_hconv_clc p k)

/-- Convergence at the finish level `k - 3` (follows from convergence at `k - 2`
    since capacity is monotone in level). -/
theorem numStages_hconv (p : Params) (k : ℕ) :
    p.γ * capacity p k (numStages p k) (k - 3) < 1 := by
  have h := numStages_hconv_cl p k
  have hle : k - 3 ≤ k - 2 := by omega
  have hcap_le : capacity p k (numStages p k) (k - 3) ≤
      capacity p k (numStages p k) (k - 2) := by
    unfold capacity
    have h2k : (0:ℚ) ≤ (2:ℚ) ^ k * p.ν ^ numStages p k := by
      exact mul_nonneg (by positivity) (pow_nonneg p.hν_pos.le _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.hA.le hle) h2k
  calc p.γ * capacity p k (numStages p k) (k - 3)
      ≤ p.γ * capacity p k (numStages p k) (k - 2) :=
        mul_le_mul_of_nonneg_left hcap_le p.hγ_pos.le
    _ < 1 := h

/-- Helper: `γc * cap(t) ≥ 1` when `(1/ν)^t < γc * 2^k * A^(k-2)`. -/
private theorem cap_ge_one_of_ceilLog_gt (p : Params) (k t : ℕ)
    (h_gt : (1 / p.ν) ^ t < p.γc * ↑(2 ^ k) * p.A ^ (k - 2)) :
    1 < p.γc * capacity p k t (k - 2) := by
  set x := p.γc * ↑(2 ^ k) * p.A ^ (k - 2)
  have hνt_pos : (0:ℚ) < p.ν ^ t := pow_pos p.hν_pos _
  rw [one_div, inv_pow] at h_gt
  -- (ν^t)⁻¹ < x, multiply both sides by ν^t
  have h1 : 1 < x * p.ν ^ t :=
    calc (1:ℚ) = (p.ν ^ t)⁻¹ * p.ν ^ t := (inv_mul_cancel₀ (ne_of_gt hνt_pos)).symm
      _ < x * p.ν ^ t := mul_lt_mul_of_pos_right h_gt hνt_pos
  have h_cap_eq : p.γc * capacity p k t (k - 2) = x * p.ν ^ t := by
    unfold capacity; ring
  linarith

/-- Pre-convergence: for `t < numStages`, capacity at the convergence level
    hasn't yet dropped below `1/γ`. -/
theorem numStages_pre (p : Params) (k : ℕ) (t : ℕ) (ht : t < numStages p k) :
    1 ≤ p.γc * capacity p k t (k - 2) := by
  set n := Rat.ceilLog (1 / p.ν) (p.γc * ↑(2 ^ k) * p.A ^ (k - 2)) with hn_def
  have hbase : (1:ℚ) < 1 / p.ν := by
    rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨p.hν_pos, p.hν_lt⟩
  have hx_pos : (0:ℚ) < p.γc * ↑(2 ^ k) * p.A ^ (k - 2) :=
    mul_pos (mul_pos p.γc_pos (show (0:ℚ) < ↑(2 ^ k) by exact_mod_cast Nat.two_pow_pos k))
      (pow_pos (by linarith [p.hA]) _)
  -- Extract t ≤ n from the numStages definition
  have ht_le_n : t ≤ n := by
    by_contra h; push Not at h
    -- t > n, but numStages ≤ n + 1
    have : numStages p k ≤ n + 1 := by
      show (if p.γc * capacity p k n (k - 2) < 1 then n else n + 1) ≤ n + 1
      split <;> omega
    omega
  rcases Nat.eq_or_lt_of_le ht_le_n with rfl | hlt
  · -- t = n, and numStages = n + 1 (else branch), so ¬(γ * cap(n) < 1)
    have : ¬ (p.γc * capacity p k n (k - 2) < 1) := by
      intro h_lt
      have : numStages p k = n := by show (if p.γc * capacity p k n (k - 2) < 1 then n else n + 1) = n; rw [ite_eq_left h_lt]
      omega
    push Not at this; exact this
  · -- t < n: ceilLog_gt gives (1/ν)^t < x, so γ * cap(t) > 1
    exact le_of_lt (cap_ge_one_of_ceilLog_gt p k t (Rat.ceilLog_gt _ _ hbase hx_pos hlt))

/-- For `t ≤ numStages`, capacity at `numStages` ≤ capacity at `t`.
    Since `ν < 1`, capacity decreases with stage number. -/
theorem numStages_cap_mono (p : Params) (k t l : ℕ)
    (ht : t ≤ numStages p k) :
    capacity p k (numStages p k) l ≤ capacity p k t l := by
  unfold capacity
  have hν_le := pow_le_pow_of_le_one p.hν_pos.le p.hν_lt.le ht
  have hAl : (0:ℚ) ≤ p.A ^ l := pow_nonneg (by linarith [p.hA]) _
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν_le hAl)
              (show (0:ℚ) ≤ (2:ℚ) ^ k by positivity),
            show (2:ℚ)^k * p.ν ^ numStages p k * p.A^l =
              (2:ℚ)^k * (p.ν ^ numStages p k * p.A^l) from by ring,
            show (2:ℚ)^k * p.ν^t * p.A^l = (2:ℚ)^k * (p.ν^t * p.A^l) from by ring]

/-- `numStages ≥ 1` for `k ≥ 4`: initial capacity is too large for convergence at `t = 0`. -/
theorem numStages_pos (p : Params) (k : ℕ) (hk : 4 ≤ k) : 0 < numStages p k := by
  by_contra h; simp only [not_lt, Nat.le_zero] at h
  have hconv : p.γc * capacity p k 0 (k - 2) < 1 := by
    have := numStages_hconv_clc p k; rwa [h] at this
  unfold capacity at hconv; simp only [pow_zero, mul_one] at hconv
  rw [show k - 2 = 2 + (k - 4) from by omega, pow_add] at hconv
  have h1 := p.one_le_γc_A2
  have h3 : (1:ℚ) ≤ p.A ^ (k - 4) := one_le_pow₀ p.hA.le
  have h2k : (1:ℚ) ≤ (2:ℚ) ^ k := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)
  linarith [show p.γc * ((2:ℚ) ^ k * (p.A ^ 2 * p.A ^ (k - 4))) =
    (p.γc * p.A ^ 2) * ((2:ℚ) ^ k * p.A ^ (k - 4)) from by ring,
    one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2k h3)]

/-! **Stages per level** -/

/-- Below `numStages` the convergence test fails, so any `t` passing it bounds `numStages`. -/
theorem numStages_le_of_conv (p : Params) (k t : ℕ)
    (h : p.γc * capacity p k t (k - 2) < 1) : numStages p k ≤ t := by
  by_contra hlt; push Not at hlt
  linarith [numStages_pre p k t hlt]

/-- `(2A)^k · ν^T ≤ 1` once `sb · T ≥ sa · k`. -/
theorem pow_mul_pow_le_one (p : Params) (k T : ℕ) (hT : p.sa * k ≤ p.sb * T) :
    (2 * p.A) ^ k * p.ν ^ T ≤ 1 := by
  have h2A : (0:ℚ) ≤ 2 * p.A := by linarith [p.hA]
  have hν := p.hν_pos.le
  have hsf := p.hsf
  set B := 2 * p.A
  set ν := p.ν
  have hx : (0:ℚ) ≤ B ^ k * ν ^ T := by positivity
  have hb : (B ^ k * ν ^ T) ^ p.sb ≤ 1 := by
    have hνT : ν ^ (p.sb * T) ≤ ν ^ (p.sa * k) :=
      pow_le_pow_of_le_one hν p.hν_lt.le hT
    have e1 : (B ^ k * ν ^ T) ^ p.sb = B ^ (k * p.sb) * ν ^ (p.sb * T) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm T]
    have e2 : B ^ (k * p.sb) * ν ^ (p.sa * k) = (ν ^ p.sa * B ^ p.sb) ^ k := by
      rw [mul_pow (ν ^ p.sa), ← pow_mul, ← pow_mul, Nat.mul_comm k p.sb, mul_comm]
    rw [e1]
    calc B ^ (k * p.sb) * ν ^ (p.sb * T) ≤ B ^ (k * p.sb) * ν ^ (p.sa * k) :=
          mul_le_mul_of_nonneg_left hνT (by positivity)
      _ = (ν ^ p.sa * B ^ p.sb) ^ k := e2
      _ ≤ 1 := pow_le_one₀ (by positivity) hsf
  exact (pow_le_one_iff_of_nonneg hx (by have := p.hsb; omega)).mp hb

/-- **Stages per level.** `numStages p k + 2 ≤ T` whenever `sb · T ≥ sa · k` and `T ≥ 2`, for
    `k ≥ 2`. The `+ 2` comes from `γc < ν² A²` (by `hleaf`), and pays for the finish step. -/
theorem numStages_add_two_le (p : Params) (k T : ℕ) (hk : 2 ≤ k) (hT2 : 2 ≤ T)
    (hT : p.sa * k ≤ p.sb * T) : numStages p k + 2 ≤ T := by
  have h1 := pow_mul_pow_le_one p k T hT
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 2 := ⟨T - 2, by omega⟩
  suffices h : numStages p (k' + 2) ≤ T' by omega
  apply numStages_le_of_conv
  rw [Nat.add_sub_cancel]
  have hA : (0:ℚ) < p.A := by linarith [p.hA]
  have hν := p.hν_pos
  -- γc < ν² A²: γc ≤ 1/2 or 1/A², and ν A ≥ 9/2
  have hγc : p.γc < p.ν ^ 2 * p.A ^ 2 := by
    -- `4 γc ≤ ν (ν − 1/(2A)) < ν² ≤ ν² A²`
    have h1 : 4 * p.γc ≤ p.ν * (p.ν - 1 / (2 * p.A)) := p.hleaf
    have h2 : 0 < p.ν * (1 / (2 * p.A)) := by positivity
    have hA2 : (1:ℚ) < p.A ^ 2 := by nlinarith [p.hA]
    have h3 : p.ν ^ 2 ≤ p.ν ^ 2 * p.A ^ 2 := le_mul_of_one_le_right (by positivity) hA2.le
    nlinarith [p.γc_pos]
  have hcap : capacity p (k' + 2) T' k' * (p.ν ^ 2 * p.A ^ 2) =
      (2 * p.A) ^ (k' + 2) * p.ν ^ (T' + 2) := by
    unfold capacity; ring
  have hpos := capacity_pos p (k' + 2) T' k'
  calc p.γc * capacity p (k' + 2) T' k'
      < p.ν ^ 2 * p.A ^ 2 * capacity p (k' + 2) T' k' := mul_lt_mul_of_pos_right hγc hpos
    _ = (2 * p.A) ^ (k' + 2) * p.ν ^ (T' + 2) := by rw [mul_comm]; exact hcap
    _ ≤ 1 := h1

end
