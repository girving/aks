module
/-
  # General Halver for Arbitrary Sizes

  Builds a `HalverFamily ε` for any `ε > 0` with **zero graph squarings**:

  1. **Base MGG quotient halver (`mggBaseNet`):** Apply `konigQuotientHalver`
     directly to the unsquared degree-8 Margulis–Gabber–Galil graph `mgg n`
     (`Q₀ = 50`, spectral gap `≤ 5√2 / 8`), yielding a `(48 / 100)`-halver
     of uniform depth `≤ 880`.
  2. **Three-shot coarse-to-fine brickwork (`mggCoreNet`):** Compose three
     `brickNet` stages (`AKS/Halver/Brickwork.lean`) certified by `decide +kernel`
     through the 1-trace ratio simulator `evalU`:
     - Shot 1 (`[1, 12, 20, 32, 52, 84]`): `48/100 → 3279/10000`, depth `≤ 176,880`
     - Shot 2 (`[1, 4, 6, 8, 12, 18, 28]`): `3279/10000 → 327/10000`, depth `≤ 13,619,760`
     - Shot 3 (`[1, 2, 2, 4, 4, 4, 4]`): `327/10000 → 60/100000`, depth `≤ 286,014,960`
  3. **Arbitrary `ε > 0` and exact-divisibility wrapper (`halvers`):** For
     `ε < 1 / 800`, iterate the analytical 4-block step `brickHalf_isEpsilonHalver`
     `3 * k` times (`(3 / 4)^3 = 27 / 64 < 1 / 2`), then lift from `B`-divisible
     half-sizes to all `m : ℕ` via `wrapExact` (`AKS/Halver/Amplify.lean`), giving
     depth `3 × 286,014,960 = 858,044,880` at `ε = 1 / 800`.

  Key results:
  - `mggHalverNet`: unsquared MGG quotient halver at `2 * m` wires for any `m ≥ 1`
  - `mggHalverNet_isEpsilonHalver`: the halver property (degree 8, zero squaring)
  - `mggHalverNet_depth_le`: m-independent depth bound `8 * (2 * Q0 + 10)`
  - `halvers`: concrete entry point for arbitrary `ε > 0`
  - `halverDepth`, `halverDepth_antitone`: depth bound and antitonicity in `ε`
-/

public import AKS.Halver.Quotient
public import AKS.Halver.Empty
public import AKS.Halver.Amplify
public import AKS.MGG.Spectral
public import AKS.Misc.Log

@[expose] public section


/-! **MGG Quotient Halver (Degree 8, Zero Squaring)** -/

/-- Side length of the MGG graph for target size `m`:
    `n = max 3 (√(Q₀ * m) + 1)`, ensuring `n ≥ 3` and `n² ≥ Q₀ * m + 1 > m`. -/
def mggSideLen (Q0 m : ℕ) : ℕ := max 3 (Nat.sqrt (Q0 * m) + 1)

/-- Depth factor: upper bound on `n² / m + 1` independent of `m`. -/
def mggDepthFactor (Q0 : ℕ) : ℕ := 2 * Q0 + 10

/-- `m ≤ n²` where `n = mggSideLen Q0 m`, when `Q0 ≥ 1`. -/
lemma mggSideLen_sq_ge (Q0 m : ℕ) (hQ0 : 1 ≤ Q0) :
    m ≤ mggSideLen Q0 m * mggSideLen Q0 m := by
  unfold mggSideLen
  have h1 : Q0 * m < (Nat.sqrt (Q0 * m) + 1) ^ 2 := Nat.lt_succ_sqrt' (Q0 * m)
  have h2 : m ≤ Q0 * m := Nat.le_mul_of_pos_left m (by omega)
  have h4 : m ≤ (Nat.sqrt (Q0 * m) + 1) * (Nat.sqrt (Q0 * m) + 1) := by rw [← sq]; omega
  exact h4.trans (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

/-- `Q0 ≤ n² / m` where `n = mggSideLen Q0 m`, when `m > 0`. -/
lemma mggSideLen_div_ge (Q0 m : ℕ) (hm : 0 < m) :
    Q0 ≤ mggSideLen Q0 m * mggSideLen Q0 m / m := by
  rw [Nat.le_div_iff_mul_le hm]; unfold mggSideLen
  have h1 : Q0 * m < (Nat.sqrt (Q0 * m) + 1) ^ 2 := Nat.lt_succ_sqrt' (Q0 * m)
  exact (show Q0 * m ≤ (Nat.sqrt (Q0 * m) + 1) * (Nat.sqrt (Q0 * m) + 1) by rw [← sq]; omega).trans
    (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

/-- `n² / m + 1 ≤ mggDepthFactor Q0` when `m > 0`. -/
lemma mggSideLen_div_le (Q0 m : ℕ) (hm : 0 < m) :
    mggSideLen Q0 m * mggSideLen Q0 m / m + 1 ≤ mggDepthFactor Q0 := by
  unfold mggSideLen mggDepthFactor
  set s := Nat.sqrt (Q0 * m)
  have hs2 : s * s ≤ Q0 * m := Nat.sqrt_le (Q0 * m)
  have hn2_le : max 3 (s + 1) * max 3 (s + 1) ≤ 2 * Q0 * m + 9 := by
    by_cases h : s + 1 ≤ 3
    · rw [max_eq_left h]; omega
    · push_neg at h; rw [max_eq_right (by omega)]
      have : 2 * s ≤ s * s + 1 := by nlinarith
      nlinarith
  have hdiv1 : max 3 (s + 1) * max 3 (s + 1) / m ≤ (2 * Q0 * m + 9) / m :=
    Nat.div_le_div_right hn2_le
  have hdiv2 : (2 * Q0 * m + 9) / m ≤ 2 * Q0 + 9 := by
    rw [show 2 * Q0 * m + 9 = 9 + m * (2 * Q0) from by ring, Nat.add_mul_div_left 9 (2 * Q0) hm]
    have : 9 / m ≤ 9 := Nat.div_le_self 9 m; omega
  omega

/-- Halver network for target size `m ≥ 1`, using the unsquared degree-8 MGG graph. -/
def mggHalverNet (Q0 m : ℕ) (hm : 0 < m) : ComparatorNetwork (2 * m) :=
  konigQuotientHalver (mgg (mggSideLen Q0 m)) m hm (by decide)

/-- The unsquared MGG halver is an `ε`-halver whenever
    `(Q0 + 1) * (ε² - (25 / 32) * (1 - ε)²) ≥ 2 * ε`.
    Uses `spectralGap_mgg` (`≤ 5√2 / 8`, whose square is `25 / 32`) directly. -/
theorem mggHalverNet_isEpsilonHalver (Q0 m : ℕ) (hm : 0 < m) (hQ0 : 1 ≤ Q0)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hQ0A : ((Q0 : ℝ) + 1) * (ε ^ 2 - (25 / 32 : ℝ) * (1 - ε) ^ 2) ≥ 2 * ε) :
    IsEpsilonHalver (mggHalverNet Q0 m hm) ε := by
  unfold mggHalverNet
  set n := mggSideLen Q0 m
  set β : ℝ := 5 * Real.sqrt 2 / 8
  have hβ_sq : β ^ 2 = 25 / 32 := by
    simp only [β, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hβ_nn : 0 ≤ β := by positivity
  have hβ1 : β < 1 := by
    have : β ^ 2 < 1 ^ 2 := by rw [hβ_sq]; norm_num
    nlinarith
  have hQ0_le : (Q0 : ℝ) ≤ ((n * n / m : ℕ) : ℝ) := by exact_mod_cast mggSideLen_div_ge Q0 m hm
  set q : ℝ := ((n * n / m : ℕ) : ℝ)
  set A : ℝ := ε ^ 2 - β ^ 2 * (1 - ε) ^ 2
  have hQ0A' : ((Q0 : ℝ) + 1) * A ≥ 2 * ε := by simp only [A, hβ_sq]; exact hQ0A
  have hA_pos : 0 < A := by
    have : (0 : ℝ) < (Q0 : ℝ) + 1 := by positivity
    nlinarith
  have hε_cond : (q + 1) ^ 2 * A > (2 * q + 1) * ε := by
    have h1 : 2 * ε ≤ (q + 1) * A := hQ0A'.trans (mul_le_mul_of_nonneg_right (by linarith) hA_pos.le)
    have h2 : (2 * q + 2) * ε ≤ (q + 1) ^ 2 * A := by
      calc (2 * q + 2) * ε = (q + 1) * (2 * ε) := by ring
        _ ≤ (q + 1) * ((q + 1) * A) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (q + 1) ^ 2 * A := by ring
    linarith
  exact konigQuotientHalver_isEpsilonHalver (mgg n) hm (mggSideLen_sq_ge Q0 m hQ0) (by decide)
    ε β (spectralGap_mgg n (le_max_left _ _)) hβ_nn hβ1 hε_pos.le hε_cond

/-- Depth bound for the unsquared MGG halver: `depth ≤ 8 * mggDepthFactor Q0`. -/
theorem mggHalverNet_depth_le (Q0 m : ℕ) (hm : 0 < m) :
    (mggHalverNet Q0 m hm).depth ≤ 8 * mggDepthFactor Q0 :=
  (konigQuotientHalver_depth_le (mgg (mggSideLen Q0 m)) m hm (by decide)).trans
    (Nat.mul_le_mul_left 8 (mggSideLen_div_le Q0 m hm))

/-- Base `(48 / 100)`-halver on `2 * (1 * q)` wires from unsquared MGG (`Q₀ = 50`, depth `≤ 880`). -/
def mggBaseNet (q : ℕ) : ComparatorNetwork (2 * (1 * q)) :=
  if hq : 0 < q then (mggHalverNet 50 q hq).cast (by ring)
  else (⟨[]⟩ : ComparatorNetwork 0).cast (by omega)

theorem mggBaseNet_isEpsilonHalver (q : ℕ) :
    IsEpsilonHalver (mggBaseNet q) ((48 : ℝ) / 100) := by
  unfold mggBaseNet; split
  · next hq =>
    exact (ComparatorNetwork.cast_isEpsilonHalver _ _ _).mpr
      (mggHalverNet_isEpsilonHalver 50 q hq (by omega) (by norm_num) (by norm_num))
  · exact (ComparatorNetwork.cast_isEpsilonHalver _ _ _).mpr (emptyNet_isEpsilonHalver _)

theorem mggBaseNet_depth_le (q : ℕ) : (mggBaseNet q).depth ≤ 880 := by
  unfold mggBaseNet; split
  · next hq =>
    rw [ComparatorNetwork.cast_depth]
    exact mggHalverNet_depth_le 50 q hq
  · rw [ComparatorNetwork.cast_depth, emptyNet_depth]; exact Nat.zero_le _


/-! **Three-Shot Coarse-to-Fine Brickwork (`48 / 100 → 60 / 100000`)** -/

/-- Shot 1 schedule (`sum = 201`, `half = 32`): `48/100 → 3279/10000`. -/
def shot1Sched : List ℕ := [1, 12, 20, 32, 52, 84]

lemma shot1_cert :
    evalU 48 100 10000 shot1Sched * 10000 ≤ 3279 * (2 ^ (shot1Sched.length - 1) * 10000) := by
  decide +kernel

/-- Shot 1 amplified `(3279 / 10000)`-halver on `2 * (32 * q)` wires of depth `≤ 176,880`. -/
def shot1Net (q : ℕ) : ComparatorNetwork (2 * (32 * q)) :=
  (brickNet 1 mggBaseNet shot1Sched q).cast
    (by simp only [shot1Sched, List.length_cons, List.length_nil]; ring)

theorem shot1Net_isEpsilonHalver (q : ℕ) :
    IsEpsilonHalver (shot1Net q) ((3279 : ℝ) / 10000) :=
  (ComparatorNetwork.cast_isEpsilonHalver _ _ _).mpr <|
    brickNet_isEpsilonHalver (en := 48) (ed := 100) (K := 10000) (outNum := 3279) (outDen := 10000)
      (by omega) (by omega) (by omega) (by omega)
      mggBaseNet_isEpsilonHalver shot1Sched (by decide) shot1_cert q

theorem shot1Net_depth_le (q : ℕ) : (shot1Net q).depth ≤ 176880 := by
  rw [shot1Net, ComparatorNetwork.cast_depth]
  exact (brickNet_depth_le mggBaseNet_depth_le shot1Sched (by decide) q).trans (by decide)

/-- Shot 2 schedule (`sum = 77`, `half = 64`): `3279/10000 → 327/10000`. -/
def shot2Sched : List ℕ := [1, 4, 6, 8, 12, 18, 28]

lemma shot2_cert :
    evalU 3279 10000 10000 shot2Sched * 10000 ≤ 327 * (2 ^ (shot2Sched.length - 1) * 10000) := by
  decide +kernel

/-- Shot 2 amplified `(327 / 10000)`-halver on `2 * (2048 * q)` wires of depth `≤ 13,619,760`. -/
def shot2Net (q : ℕ) : ComparatorNetwork (2 * (2048 * q)) :=
  (brickNet 32 shot1Net shot2Sched q).cast
    (by simp only [shot2Sched, List.length_cons, List.length_nil]; ring)

theorem shot2Net_isEpsilonHalver (q : ℕ) :
    IsEpsilonHalver (shot2Net q) ((327 : ℝ) / 10000) :=
  (ComparatorNetwork.cast_isEpsilonHalver _ _ _).mpr <|
    brickNet_isEpsilonHalver (en := 3279) (ed := 10000) (K := 10000) (outNum := 327) (outDen := 10000)
      (by omega) (by omega) (by omega) (by omega)
      shot1Net_isEpsilonHalver shot2Sched (by decide) shot2_cert q

theorem shot2Net_depth_le (q : ℕ) : (shot2Net q).depth ≤ 13619760 := by
  rw [shot2Net, ComparatorNetwork.cast_depth]
  exact (brickNet_depth_le shot1Net_depth_le shot2Sched (by decide) q).trans (by decide)

/-- Shot 3 schedule (`sum = 21`, `half = 64`): `327/10000 → 60/100000`. -/
def shot3Sched : List ℕ := [1, 2, 2, 4, 4, 4, 4]

lemma shot3_cert :
    evalU 327 10000 10000 shot3Sched * 100000 ≤ 60 * (2 ^ (shot3Sched.length - 1) * 10000) := by
  decide +kernel

/-- Core `(60 / 100000)`-halver on `2 * (131072 * q)` wires of depth `≤ 286,014,960`. -/
def mggCoreNet (q : ℕ) : ComparatorNetwork (2 * (131072 * q)) :=
  (brickNet 2048 shot2Net shot3Sched q).cast
    (by simp only [shot3Sched, List.length_cons, List.length_nil]; ring)

theorem mggCoreNet_isEpsilonHalver (q : ℕ) :
    IsEpsilonHalver (mggCoreNet q) ((60 : ℝ) / 100000) :=
  (ComparatorNetwork.cast_isEpsilonHalver _ _ _).mpr <|
    brickNet_isEpsilonHalver (en := 327) (ed := 10000) (K := 10000) (outNum := 60) (outDen := 100000)
      (by omega) (by omega) (by omega) (by omega)
      shot2Net_isEpsilonHalver shot3Sched (by decide) shot3_cert q

theorem mggCoreNet_depth_le (q : ℕ) : (mggCoreNet q).depth ≤ 286014960 := by
  rw [mggCoreNet, ComparatorNetwork.cast_depth]
  exact (brickNet_depth_le shot2Net_depth_le shot3Sched (by decide) q).trans (by decide)


/-! **Iterated Halving & Concrete Halver Family** -/

/-- Iterate the 4-block analytical halving step `s` times on `mggCoreNet`,
    reducing error by `(3 / 4)^s` at depth `≤ 286,014,960 * 3^s`. -/
def iterQuarter : (s : ℕ) → (q : ℕ) → ComparatorNetwork (2 * (2 ^ s * 131072 * q))
  | 0, q => (mggCoreNet q).cast (by ring)
  | s + 1, q =>
    (brickNet (2 ^ s * 131072) (iterQuarter s) [1, 2] q).cast
      (by simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, pow_succ]; ring)

theorem iterQuarter_isEpsilonHalver (s q : ℕ) :
    IsEpsilonHalver (iterQuarter s q) (((60 : ℝ) / 100000) * (3 / 4 : ℝ) ^ s) := by
  induction s generalizing q with
  | zero =>
    simp only [iterQuarter, pow_zero, mul_one]
    exact (ComparatorNetwork.cast_isEpsilonHalver _ _ _).mpr (mggCoreNet_isEpsilonHalver q)
  | succ s ih =>
    have hε0 : (0 : ℝ) ≤ (60 / 100000 : ℝ) * (3 / 4 : ℝ) ^ s := by positivity
    have hε6 : (60 / 100000 : ℝ) * (3 / 4 : ℝ) ^ s ≤ 1 / 6 := by
      have hpow : (3 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h := brickHalf_isEpsilonHalver hε0 hε6 ih q
    rw [show (60 / 100000 : ℝ) * (3 / 4 : ℝ) ^ (s + 1) = (3 / 4 : ℝ) * ((60 / 100000 : ℝ) * (3 / 4 : ℝ) ^ s) from by
      rw [pow_succ]; ring]
    exact (ComparatorNetwork.cast_isEpsilonHalver _ _ _).mpr h

theorem iterQuarter_depth_le (s q : ℕ) :
    (iterQuarter s q).depth ≤ 286014960 * 3 ^ s := by
  induction s generalizing q with
  | zero =>
    simp only [iterQuarter, ComparatorNetwork.cast_depth, pow_zero, Nat.mul_one]
    exact mggCoreNet_depth_le q
  | succ s ih =>
    rw [iterQuarter, ComparatorNetwork.cast_depth]
    have h := brickNet_depth_le ih [1, 2] (by decide) q
    calc _ ≤ ([1, 2] : List ℕ).sum * (286014960 * 3 ^ s) := h
      _ = 286014960 * 3 ^ (s + 1) := by
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero, pow_succ]; ring

/-- Number of extra halving rounds (`(3 / 4)^3 = 27 / 64 < 1 / 2`) beyond `1 / 800`.
    Carries `_hε` so `halverDepth` retains its `0 < ε` argument for `Separator/General.lean`. -/
def extraHalvings (ε : ℚ) (_hε : 0 < ε) : ℕ :=
  Nat.clog 2 ⌈(1 / 800 : ℚ) / ε⌉₊

/-- m-independent depth bound for halvers at error `ε`.
    Equals `858,044,880` for all `ε ≥ 1 / 800`. -/
def halverDepth (ε : ℚ) (hε : 0 < ε) : ℕ :=
  858044880 * 27 ^ extraHalvings ε hε

/-- Bitonic fallback depth `(35 + 4k)²` is dominated by `858,044,880 * 27^k`. -/
lemma bitonic_cutoff_le_halverDepth (k : ℕ) :
    (35 + 4 * k) ^ 2 ≤ 858044880 * 27 ^ k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have h1 : (35 + 4 * (k + 1)) ^ 2 ≤ 27 * (35 + 4 * k) ^ 2 := by
      have : (35 + 4 * k) * (35 + 4 * k) = (35 + 4 * k) ^ 2 := (sq _).symm
      have : (35 + 4 * (k + 1)) * (35 + 4 * (k + 1)) = (35 + 4 * (k + 1)) ^ 2 := (sq _).symm
      nlinarith
    calc (35 + 4 * (k + 1)) ^ 2 ≤ 27 * (35 + 4 * k) ^ 2 := h1
      _ ≤ 27 * (858044880 * 27 ^ k) := Nat.mul_le_mul_left 27 ih
      _ = 858044880 * 27 ^ (k + 1) := by rw [pow_succ]; ring

/-- Concrete halver family for any `ε > 0`, built via zero-squaring MGG +
    coarse-to-fine brickwork (`AKS/Halver/Brickwork.lean`) + 3-step exact wrapper
    (`AKS/Halver/Amplify.lean`). -/
def halvers (ε : ℚ) (hε : 0 < ε) : HalverFamily ε where
  depth := halverDepth ε hε
  net m :=
    let k := extraHalvings ε hε
    wrapExact (2 ^ (3 * k) * 131072) (2 ^ (34 + 4 * k)) (iterQuarter (3 * k)) m
  isHalver m := by
    set k := extraHalvings ε hε
    have hB : 0 < 2 ^ (3 * k) * 131072 := by positivity
    have hM₀ : 2 * (2 ^ (3 * k) * 131072) ≤ 2 ^ (34 + 4 * k) := by
      have : 2 * (2 ^ (3 * k) * 131072) = 2 ^ (18 + 3 * k) := by
        rw [show (131072 : ℕ) = 2 ^ 17 from by decide]; ring
      rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hε0 : (0 : ℝ) ≤ (60 / 100000 : ℝ) * (3 / 4 : ℝ) ^ (3 * k) := by positivity
    have hε1 : (60 / 100000 : ℝ) * (3 / 4 : ℝ) ^ (3 * k) ≤ 1 / 2 := by
      have hpow : (3 / 4 : ℝ) ^ (3 * k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hw := wrapExact_isEpsilonHalver hB hM₀ hε0 hε1 (iterQuarter_isEpsilonHalver (3 * k)) m
    apply hw.mono
    have hpow1 : (3 / 4 : ℝ) ^ (3 * k) ≤ (1 / 2 : ℝ) ^ k := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (3 / 4 : ℝ) ^ 3 ≤ 1 / 2) k
    have hBM : 4 * ((2 ^ (3 * k) * 131072 : ℕ) : ℝ) / ((2 ^ (34 + 4 * k) : ℕ) : ℝ) =
        (1 / 32768 : ℝ) * (1 / 2 : ℝ) ^ k := by
      push_cast
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have hpow : (2 : ℝ) ^ (34 + 4 * k) = 2 ^ 19 * 2 ^ (3 * k) * 2 ^ 15 * 2 ^ k := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      rw [hpow, one_div_pow, mul_one_div]
      field_simp [h2ne]; norm_num
    have h2k : (1 / 800 : ℝ) ≤ (ε : ℝ) * (2 : ℝ) ^ k := by
      have hceil : (1 / 800 : ℚ) / ε ≤ (⌈(1 / 800 : ℚ) / ε⌉₊ : ℚ) := Nat.le_ceil _
      have hclog : (⌈(1 / 800 : ℚ) / ε⌉₊ : ℚ) ≤ (2 ^ k : ℕ) := by
        exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) ⌈(1 / 800 : ℚ) / ε⌉₊
      have hq : (1 / 800 : ℚ) / ε ≤ (2 : ℚ) ^ k := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hceil.trans hclog
      have hr : (1 / 800 : ℝ) / (ε : ℝ) ≤ (2 : ℝ) ^ k := by
        have := Rat.cast_le (K := ℝ).mpr hq
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using this
      have hmul := (div_le_iff₀ (Rat.cast_pos.mpr hε)).mp hr
      linarith
    have h12k : (1 / 800 : ℝ) * (1 / 2 : ℝ) ^ k ≤ (ε : ℝ) := by
      rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
      exact h2k
    have hsum : 2 * ((60 / 100000 : ℝ) * (3 / 4 : ℝ) ^ (3 * k)) +
        4 * ((2 ^ (3 * k) * 131072 : ℕ) : ℝ) / ((2 ^ (34 + 4 * k) : ℕ) : ℝ) ≤
        (1 / 800 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [hBM]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    exact hsum.trans h12k
  depth_le m := by
    set k := extraHalvings ε hε
    have hd_eq : 3 * (286014960 * 3 ^ (3 * k)) = halverDepth ε hε := by
      simp only [halverDepth, k, pow_mul, show (3 : ℕ) ^ 3 = 27 from rfl]; ring
    have hbit : (Nat.clog 2 (2 * 2 ^ (34 + 4 * k))) ^ 2 ≤ 3 * (286014960 * 3 ^ (3 * k)) := by
      have hcl : Nat.clog 2 (2 * 2 ^ (34 + 4 * k)) = 35 + 4 * k := by
        rw [show 2 * 2 ^ (34 + 4 * k) = 2 ^ (35 + 4 * k) from by
            rw [show 35 + 4 * k = (34 + 4 * k) + 1 from by omega, pow_succ]; ring,
          Nat.clog_pow 2 (35 + 4 * k) (by omega)]
      rw [hcl, hd_eq]; exact bitonic_cutoff_le_halverDepth k
    rw [← hd_eq]
    exact wrapExact_depth_le (iterQuarter_depth_le (3 * k)) hbit m

/-- Halver depth is antitone in `ε`: larger error tolerance needs fewer
    halving rounds and therefore smaller depth. -/
theorem halverDepth_antitone {ε₁ ε₂ : ℚ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (h : ε₁ ≤ ε₂) :
    halverDepth ε₂ hε₂ ≤ halverDepth ε₁ hε₁ := by
  unfold halverDepth extraHalvings
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.clog_mono_right 2
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_left (by norm_num) hε₁ h

end
