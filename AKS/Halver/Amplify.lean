module
/-
  # Halver Amplification Bridges: Analytical Halving & Exact-Divisibility Wrapper

  Completes the brickwork halver amplification pipeline (`AKS/Halver/Brickwork.lean`):

  1. **Analytical 4-block halving step (`brickHalf_isEpsilonHalver`):** On any
     `B`-divisible `ε`-halver family with `0 ≤ ε ≤ 1 / 6`, the 4-block brickwork
     `brickNet B H [1, 2] q` (depth `≤ 3 * d`) reduces error to `(3 / 4) * ε`.
     Three iterations reduce error by `(3 / 4)^3 = 27 / 64 < 1 / 2` at depth
     factor `27`, handling arbitrarily small `ε > 0`.
  2. **3-step exact-divisibility wrapper (`wrapExact`):** Lifts any `B`-divisible
     `ε`-halver `H_B` of depth `≤ d` to ALL `m : ℕ` via `bitonicNetwork (2 * m)`
     below `M₀` and three shifted copies of `H_B (m / B)` at offsets `0`, `2 * (m % B)`,
     and `m % B` for `m ≥ M₀`, achieving depth `≤ 3 * d` (`wrapExact_depth_le`) and
     error `≤ 2 * ε + 4 * B / M₀` (`wrapExact_isEpsilonHalver`).
-/

public import AKS.Halver.Brickwork

@[expose] public section


/-! **Analytical 4-Block Halving Step (`ε → 3/4 · ε` for `ε ≤ 1/6`)** -/

/-- Pure real algebra closing the 4-branch max bound for `brickHalf_isEpsilonHalver`. -/
lemma brickHalf_alg {ε k q T1 T2 T3 : ℝ}
    (hε0 : 0 ≤ ε) (hε6 : ε ≤ 1 / 6) (hk_nn : 0 ≤ k) (hk_r : k ≤ 2 * q)
    (hT1 : T1 ≤ max ((2 * ε - ε * ε) * k) ((1 - ε + ε * ε) * k - (1 - 2 * ε) * q))
    (hT3 : T3 ≤ ε * ε * k)
    (hT2 : T2 ≤ max (ε * T1 + (1 - ε) * T3) ((1 - ε) * T1 + ε * T3 - (1 - 2 * ε) * q)) :
    T2 ≤ 3 / 4 * ε * k := by
  have hε2 : ε * ε ≤ 1 / 6 * ε := by nlinarith
  have hε3 : ε * ε * ε ≤ 1 / 36 * ε := by nlinarith
  have hq0 : (1 - 2 * ε) / 2 * k ≤ (1 - 2 * ε) * q := by nlinarith
  have h1e : 0 ≤ 1 - ε := by linarith
  rcases le_max_iff.mp hT1 with h1 | h2 <;> rcases le_max_iff.mp hT2 with h3 | h4
  · have ha := mul_le_mul_of_nonneg_left h1 hε0; have hb := mul_le_mul_of_nonneg_left hT3 h1e
    have hp : ε * (2 * ε - ε * ε) + (1 - ε) * (ε * ε) ≤ 3 / 4 * ε := by nlinarith
    exact (show T2 ≤ _ * k by have : ε * ((2 * ε - ε * ε) * k) + (1 - ε) * (ε * ε * k) =
      (ε * (2 * ε - ε * ε) + (1 - ε) * (ε * ε)) * k := (by ring); linarith).trans
      (mul_le_mul_of_nonneg_right hp hk_nn)
  · have ha := mul_le_mul_of_nonneg_left h1 h1e; have hb := mul_le_mul_of_nonneg_left hT3 hε0
    have hp : (1 - ε) * (2 * ε - ε * ε) + ε * (ε * ε) - (1 - 2 * ε) / 2 ≤ 3 / 4 * ε := by
      nlinarith [sq_nonneg ε]
    exact (show T2 ≤ _ * k by have : (1 - ε) * ((2 * ε - ε * ε) * k) + ε * (ε * ε * k) - (1 - 2 * ε) / 2 * k =
      ((1 - ε) * (2 * ε - ε * ε) + ε * (ε * ε) - (1 - 2 * ε) / 2) * k := (by ring); linarith).trans
      (mul_le_mul_of_nonneg_right hp hk_nn)
  · have ha := mul_le_mul_of_nonneg_left h2 hε0; have hb := mul_le_mul_of_nonneg_left hT3 h1e
    have hq := mul_le_mul_of_nonneg_left hq0 hε0
    have hp : ε * (1 - ε + ε * ε) + (1 - ε) * (ε * ε) - ε * ((1 - 2 * ε) / 2) ≤ 3 / 4 * ε := by
      nlinarith [sq_nonneg ε]
    exact (show T2 ≤ _ * k by have : ε * ((1 - ε + ε * ε) * k - (1 - 2 * ε) * q) + (1 - ε) * (ε * ε * k) +
      ε * ((1 - 2 * ε) * q) - ε * ((1 - 2 * ε) / 2 * k) =
      (ε * (1 - ε + ε * ε) + (1 - ε) * (ε * ε) - ε * ((1 - 2 * ε) / 2)) * k := (by ring); linarith).trans
      (mul_le_mul_of_nonneg_right hp hk_nn)
  · have ha := mul_le_mul_of_nonneg_left h2 h1e; have hb := mul_le_mul_of_nonneg_left hT3 hε0
    have hq := mul_le_mul_of_nonneg_left hq0 (show 0 ≤ 2 - ε by linarith)
    have hp : (1 - ε) * (1 - ε + ε * ε) + ε * (ε * ε) - (2 - ε) * ((1 - 2 * ε) / 2) ≤ 3 / 4 * ε := by
      nlinarith [sq_nonneg ε]
    exact (show T2 ≤ _ * k by have : (1 - ε) * ((1 - ε + ε * ε) * k - (1 - 2 * ε) * q) + ε * (ε * ε * k) - (1 - 2 * ε) * q +
      (2 - ε) * ((1 - 2 * ε) * q) - (2 - ε) * ((1 - 2 * ε) / 2 * k) =
      ((1 - ε) * (1 - ε + ε * ε) + ε * (ε * ε) - (2 - ε) * ((1 - 2 * ε) / 2)) * k := (by ring); linarith).trans
      (mul_le_mul_of_nonneg_right hp hk_nn)

/-- One 4-block brickwork step (`brickNet B H [1, 2] q`, depth `≤ 3 * d`) reduces any
    `0 ≤ ε ≤ 1 / 6` to `(3 / 4) * ε`. -/
theorem brickHalf_isEpsilonHalver {B : ℕ} {H : (q : ℕ) → ComparatorNetwork (2 * (B * q))} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε6 : ε ≤ 1 / 6)
    (hH : ∀ q, IsEpsilonHalver (H q) ε) (q : ℕ) :
    IsEpsilonHalver (brickNet B H [1, 2] q) ((3 / 4 : ℝ) * ε) := by
  apply isEpsilonHalver_of_bool
  intro rev b hk
  set r := B * q
  set n := 2 * (B * (2 * q))
  have hn_eq : n = 2 * (2 * r) := by dsimp only [n, r]; ring
  set k := subCount (n := n) b rev 0 n
  have hk_r : (k : ℝ) ≤ 2 * (r : ℝ) := by
    have hk' : k ≤ 2 * r := by
      have : B * (2 ^ ([1, 2].length - 1) * q) = 2 * r := by
        simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, r]; ring
      exact this ▸ hk
    exact_mod_cast hk'
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  set L0 := (H (2 * q)).shiftEmbed n 0 (by omega)
  set L1 := pairLayer (H q) n 0 2 (by omega)
  set L2 := (H q).shiftEmbed n r (by omega)
  have hexec : (brickNet B H [1, 2] q).exec b = L2.exec (L1.exec (L0.exec b)) := by
    simp only [brickNet, brickLevels, brickRounds, pairLayer, pairSpecs, L0, L1, L2, n, r,
      ComparatorNetwork.exec, List.length_cons, List.length_nil, Nat.add_sub_cancel,
      List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.foldl_append,
      Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one,
      Fin.val_zero, Fin.val_succ]
    rfl
  have htail_eq : tailCount (n := n) rev ((brickNet B H [1, 2] q).exec b) (2 * r) =
      if rev then subCount ((brickNet B H [1, 2] q).exec b) true 0 (B * (2 * q))
      else subCount ((brickNet B H [1, 2] q).exec b) false (B * (2 * q)) n := by
    cases rev <;> (simp only [tailCount, Bool.false_eq_true, ↓reduceIte,
      show 2 * r = B * (2 * q) from by dsimp only [r]; ring,
      show n - B * (2 * q) = B * (2 * q) from by omega]; rfl)
  change ((if rev then subCount ((brickNet B H [1, 2] q).exec b) true 0 (B * (2 * q))
      else subCount ((brickNet B H [1, 2] q).exec b) false (B * (2 * q)) n : ℕ) : ℝ) ≤
    3 / 4 * ε * (k : ℝ)
  rw [← htail_eq, hexec]
  set v1 := L0.exec b; set v2 := L1.exec v1
  have hS0 : tailCount (n := n) rev b 0 = k := tailCount_zero (n := n) rev b
  have hS4 : tailCount (n := n) rev b (2 * (2 * r)) = 0 := tailCount_ge_len (n := n) rev b (by omega)
  -- Stage 0: full-width halver on `[0, 4r)` gives `tailCount v1 (2r) ≤ ε · k`
  have hS1 : (tailCount rev v1 (2 * r) : ℝ) ≤ ε * (k : ℝ) := by
    have h0 := shiftEmbed_halver_mid (hH (2 * q)) (a := 0) (by omega : 0 + 2 * (B * (2 * q)) ≤ n) rev b
    have hp : (if rev then n - (0 + 2 * (B * (2 * q))) else 0) = 0 := by
      cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, n, Nat.sub_self]
    dsimp only at h0; rw [hp] at h0
    have h0' : (tailCount rev v1 (2 * r) : ℝ) ≤
        max (ε * (k : ℝ) + (1 - ε) * (0 : ℝ)) ((1 - ε) * (k : ℝ) + ε * (0 : ℝ) - (1 - 2 * ε) * (2 * (r : ℝ))) := by
      have hbr : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
      simpa only [v1, L0, hS0, Nat.zero_add, show B * (2 * q) = 2 * r from by dsimp only [r]; ring,
        hS4, hbr, Nat.cast_zero] using h0
    rcases le_max_iff.mp h0' with h1 | h2 <;> [linarith; nlinarith]
  have hS1_0 : tailCount rev v1 0 = k :=
    (shiftEmbed_preserves_tailCount (H (2 * q)) (a := 0) (by omega : 0 + 2 * (B * (2 * q)) ≤ n) rev b 0
      (by cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_le, true_or])).trans hS0
  have hS1_4 : tailCount rev v1 (4 * r) = 0 := tailCount_ge_len rev v1 (by omega)
  -- Stage 1: two parallel half-width halvers on `[0, 2r)` and `[2r, 4r)`
  have hmid1 : ∀ j : Fin 2,
      (tailCount rev v2 ((2 * j.val + 1) * r) : ℝ) ≤
        max (ε * (tailCount rev v1 (2 * j.val * r) : ℝ) + (1 - ε) * (tailCount rev v1 ((2 * j.val + 2) * r) : ℝ))
            ((1 - ε) * (tailCount rev v1 (2 * j.val * r) : ℝ) + ε * (tailCount rev v1 ((2 * j.val + 2) * r) : ℝ) -
              (1 - 2 * ε) * (r : ℝ)) := fun j ↦ by
    let idx : Fin 2 := if rev then ⟨1 - j.val, by omega⟩ else j
    let x₀ : { a : ℕ // a + 2 * r ≤ n } := ⟨0 + 2 * idx.val * r, pairOffsetFit (by omega) idx⟩
    have hx₀ : x₀ ∈ pairSpecs n r 0 2 (by omega) := by
      simp only [pairSpecs, List.mem_map, List.mem_finRange, true_and]; exact ⟨idx, rfl⟩
    have hm := foldl_shiftEmbed_mid (hH q) (pairSpecs n (B * q) 0 2 (by omega))
      (pairSpecs_pairwise n (B * q) 0 2 (by omega)) rev v1 x₀ hx₀
    have hp : (if rev then n - (x₀.1 + 2 * (B * q)) else x₀.1) = 2 * j.val * r := by
      cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, x₀, idx] <;>
        (fin_cases j <;> (dsimp only; omega))
    dsimp only at hm; rw [hp] at hm
    simpa only [v2, L1, pairLayer, show B * q = r from rfl,
      show 2 * j.val * r + r = (2 * j.val + 1) * r from by ring,
      show 2 * j.val * r + 2 * r = (2 * j.val + 2) * r from by ring] using hm
  have hT1 : (tailCount rev v2 r : ℝ) ≤
      max ((2 * ε - ε * ε) * (k : ℝ)) ((1 - ε + ε * ε) * (k : ℝ) - (1 - 2 * ε) * (r : ℝ)) := by
    have hm := hmid1 ⟨0, by omega⟩
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul, hS1_0] at hm
    rcases le_max_iff.mp hm with h1 | h2
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith)
  have hT3 : (tailCount rev v2 (3 * r) : ℝ) ≤ ε * ε * (k : ℝ) := by
    have hm := hmid1 ⟨1, by omega⟩
    simp only [Nat.mul_one, show 2 + 1 = 3 from rfl, show 2 + 2 = 4 from rfl, hS1_4,
      Nat.cast_zero, mul_zero, add_zero] at hm
    rcases le_max_iff.mp hm with h1 | h2 <;> nlinarith
  -- Stage 2: central overlapping halver on `[r, 3r)` combines `hT1` and `hT3`
  have hT2 : (tailCount rev (L2.exec v2) (2 * r) : ℝ) ≤
      max (ε * (tailCount rev v2 r : ℝ) + (1 - ε) * (tailCount rev v2 (3 * r) : ℝ))
          ((1 - ε) * (tailCount rev v2 r : ℝ) + ε * (tailCount rev v2 (3 * r) : ℝ) - (1 - 2 * ε) * (r : ℝ)) := by
    have h := shiftEmbed_halver_mid (hH q) (a := r) (by omega : r + 2 * (B * q) ≤ n) rev v2
    have hp2 : (if rev then n - (r + 2 * (B * q)) else r) = r := by
      cases rev <;> (simp only [Bool.false_eq_true, ↓reduceIte]; try omega)
    dsimp only at h; rw [hp2] at h
    simpa only [L2, show B * q = r from rfl, show r + r = 2 * r from by omega,
      show r + 2 * r = 3 * r from by omega] using h
  exact brickHalf_alg hε0 hε6 hk_nn hk_r hT1 hT3 hT2


/-! **3-Step Exact-Divisibility Wrapper (`wrapExact`)** -/

/-- Lift a halver defined on `B`-divisible half-sizes `2 * (B * q)` to all `m : ℕ`:
    uses `bitonicNetwork (2 * m)` for `m < M₀`, and three shifted copies of `H_B (m / B)`
    at offsets `0`, `2 * (m % B)`, and `m % B` for `m ≥ M₀`. -/
def wrapExact (B M₀ : ℕ) (H_B : (q : ℕ) → ComparatorNetwork (2 * (B * q)))
    (m : ℕ) : ComparatorNetwork (2 * m) :=
  if _ : m < M₀ then
    bitonicNetwork (2 * m)
  else
    let q := m / B
    let r := m % B
    have hdiv : B * q + r = m := Nat.div_add_mod m B
    let net := H_B q
    ⟨(net.shiftEmbed (2 * m) 0 (by omega)).comparators ++
     (net.shiftEmbed (2 * m) (2 * r) (by omega)).comparators ++
     (net.shiftEmbed (2 * m) r (by omega)).comparators⟩

/-- `wrapExact` has depth at most `3 * d` whenever `(⌈log₂ (2 * M₀)⌉)² ≤ 3 * d`. -/
theorem wrapExact_depth_le {B M₀ d : ℕ} {H_B : (q : ℕ) → ComparatorNetwork (2 * (B * q))}
    (hd : ∀ q, (H_B q).depth ≤ d) (hbit : (Nat.clog 2 (2 * M₀)) ^ 2 ≤ 3 * d) (m : ℕ) :
    (wrapExact B M₀ H_B m).depth ≤ 3 * d := by
  unfold wrapExact; split
  · next hlt =>
    calc (bitonicNetwork (2 * m)).depth ≤ (Nat.clog 2 (2 * m)) ^ 2 := bitonicNetwork_depth_le (2 * m)
      _ ≤ (Nat.clog 2 (2 * M₀)) ^ 2 := Nat.pow_le_pow_left (Nat.clog_mono_right 2 (by omega)) 2
      _ ≤ 3 * d := hbit
  · dsimp only
    have hdiv : B * (m / B) + m % B = m := Nat.div_add_mod m B
    set net := H_B (m / B)
    set s1 := net.shiftEmbed (2 * m) 0 (by omega)
    set s2 := net.shiftEmbed (2 * m) (2 * (m % B)) (by omega)
    set s3 := net.shiftEmbed (2 * m) (m % B) (by omega)
    have h1 : (⟨s1.comparators ++ s2.comparators ++ s3.comparators⟩ : ComparatorNetwork (2 * m)).depth ≤
        (⟨s1.comparators ++ s2.comparators⟩ : ComparatorNetwork (2 * m)).depth + s3.depth :=
      depth_append ⟨s1.comparators ++ s2.comparators⟩ s3
    have h2 : (⟨s1.comparators ++ s2.comparators⟩ : ComparatorNetwork (2 * m)).depth ≤
        s1.depth + s2.depth := depth_append s1 s2
    have hs1 : s1.depth ≤ d := (depth_shiftEmbed_le net (2 * m) 0 (by omega)).trans (hd (m / B))
    have hs2 : s2.depth ≤ d := (depth_shiftEmbed_le net (2 * m) (2 * (m % B)) (by omega)).trans (hd (m / B))
    have hs3 : s3.depth ≤ d := (depth_shiftEmbed_le net (2 * m) (m % B) (by omega)).trans (hd (m / B))
    omega

/-- Per-copy error bound for a shifted `H_B (m / B)` inside `2 * m` wires:
    the local excess over `Bq = B * (m / B)` is at most `m - Bq < B ≤ (2B / M₀) · k`. -/
lemma wrapExact_step_bound {m Bq B M₀ a : ℕ} {net : ComparatorNetwork (2 * Bq)} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hB : 0 < B) (hM₀ : 2 * B ≤ M₀) (hm : M₀ ≤ m) (hr : m - Bq < B) (hBq : Bq ≤ m)
    (hnet : IsEpsilonHalver net ε) (hfit : a + 2 * Bq ≤ 2 * m)
    (rev : Bool) (v : Fin (2 * m) → Bool) (hk : subCount v rev 0 (2 * m) ≤ m) :
    let p := if rev then 2 * m - (a + 2 * Bq) else a
    let w := (net.shiftEmbed (2 * m) a hfit).exec v
    (tailCount rev w (p + Bq) : ℝ) - (tailCount rev w (p + 2 * Bq) : ℝ) ≤
      (ε + 2 * (B : ℝ) / (M₀ : ℝ)) * (subCount v rev 0 (2 * m) : ℝ) := by
  intro p w
  set k := subCount v rev 0 (2 * m)
  have hmid := shiftEmbed_halver_mid hnet hfit rev v; dsimp only at hmid
  have hpres : tailCount rev w (p + 2 * Bq) = tailCount rev v (p + 2 * Bq) :=
    shiftEmbed_preserves_tailCount net hfit rev v (p + 2 * Bq) (by
      cases rev <;> simp only [p, Bool.false_eq_true, ↓reduceIte] <;> omega)
  rw [hpres]
  set Su := (tailCount rev v p : ℝ); set Sv := (tailCount rev v (p + 2 * Bq) : ℝ)
  have hSu_le : Su ≤ (k : ℝ) :=
    Nat.cast_le.mpr ((tailCount_antitone rev v (Nat.zero_le p)).trans_eq (tailCount_zero rev v))
  have hSv_le : Sv ≤ Su := Nat.cast_le.mpr (tailCount_antitone rev v (by omega : p ≤ p + 2 * Bq))
  have hSv_nn : 0 ≤ Sv := Nat.cast_nonneg _
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (show 0 < M₀ by omega)
  have hBM_nn : (0 : ℝ) ≤ 2 * (B : ℝ) / (M₀ : ℝ) := by positivity
  rcases le_max_iff.mp hmid with h1 | h2
  · have : ε * (Su - Sv) ≤ ε * (k : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hε0; nlinarith
  · by_cases hbig : (Bq : ℝ) < Su - Sv
    · have hk_gt : (Bq : ℝ) < (k : ℝ) := lt_of_lt_of_le hbig (by linarith)
      have hm_le : (m : ℝ) ≤ 2 * (Bq : ℝ) := by exact_mod_cast (show m ≤ 2 * Bq by omega)
      have hM₀_le : (M₀ : ℝ) ≤ 2 * (k : ℝ) := by have : (M₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
      have hB_le : ((m - Bq : ℕ) : ℝ) ≤ 2 * (B : ℝ) / (M₀ : ℝ) * (k : ℝ) := by
        have h1 : ((m - Bq : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_of_lt hr
        rw [div_mul_eq_mul_div, le_div_iff₀ hM₀_pos]; nlinarith
      have hdiff : Su - Sv - (Bq : ℝ) ≤ ((m - Bq : ℕ) : ℝ) := by
        have : (k : ℝ) - (Bq : ℝ) ≤ ((m - Bq : ℕ) : ℝ) := by
          rw [Nat.cast_sub hBq]; exact_mod_cast (show (k : ℤ) - Bq ≤ m - Bq by omega)
        linarith
      nlinarith
    · push_neg at hbig
      have : ε * (Su - Sv) ≤ ε * (k : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hε0; nlinarith

/-- Correctness of `wrapExact`: error is at most `2 * ε + 4 * B / M₀` for all `m : ℕ`.
    The first two copies (at offsets `0` and `2r`) clear the outer boundary `[2m - r, 2m)`
    for `rev = true` and `rev = false` respectively; the third copy (at offset `r`) clears
    `[m, 2m - r)` without disturbing `[2m - r, 2m)`. -/
theorem wrapExact_isEpsilonHalver {B M₀ : ℕ} {H_B : (q : ℕ) → ComparatorNetwork (2 * (B * q))} {ε : ℝ}
    (hB : 0 < B) (hM₀ : 2 * B ≤ M₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hH : ∀ q, IsEpsilonHalver (H_B q) ε) (m : ℕ) :
    IsEpsilonHalver (wrapExact B M₀ H_B m) (2 * ε + 4 * (B : ℝ) / (M₀ : ℝ)) := by
  unfold wrapExact; split
  · exact (bitonicNetwork_isEpsilonHalver m).mono (by positivity)
  · next hge =>
    push_neg at hge
    set q := m / B; set r := m % B
    have hdiv : B * q + r = m := Nat.div_add_mod m B
    have hr_lt : r < B := Nat.mod_lt m hB
    set net := H_B q
    set s1 := net.shiftEmbed (2 * m) 0 (by omega)
    set s2 := net.shiftEmbed (2 * m) (2 * r) (by omega)
    set s3 := net.shiftEmbed (2 * m) r (by omega)
    apply isEpsilonHalver_of_bool
    intro rev b hk
    set k := subCount b rev 0 (2 * m)
    have htail_eq : tailCount rev ((⟨s1.comparators ++ s2.comparators ++ s3.comparators⟩ :
        ComparatorNetwork (2 * m)).exec b) m =
        if rev then subCount ((⟨s1.comparators ++ s2.comparators ++ s3.comparators⟩ :
          ComparatorNetwork (2 * m)).exec b) true 0 m
        else subCount ((⟨s1.comparators ++ s2.comparators ++ s3.comparators⟩ :
          ComparatorNetwork (2 * m)).exec b) false m (2 * m) := by
      cases rev <;> simp only [tailCount, Bool.false_eq_true, ↓reduceIte, show 2 * m - m = m from by omega]
    rw [← htail_eq]
    have hexec : (⟨s1.comparators ++ s2.comparators ++ s3.comparators⟩ :
        ComparatorNetwork (2 * m)).exec b = s3.exec (s2.exec (s1.exec b)) := by
      simp only [ComparatorNetwork.exec, List.foldl_append]
    rw [hexec]
    set v1 := s1.exec b; set v2 := s2.exec v1; set v3 := s3.exec v2
    have hk1 : subCount v1 rev 0 (2 * m) = k := subCount_preserves s1 b rev
    have hk2 : subCount v2 rev 0 (2 * m) = k := (subCount_preserves s2 v1 rev).trans hk1
    have hs3 := wrapExact_step_bound hε0 hε1 hB hM₀ hge (by omega) (by omega) (hH q)
      (a := r) (by omega) rev v2 (hk2.symm ▸ hk)
    have hp3 : (if rev then 2 * m - (r + 2 * (B * q)) else r) = r := by
      cases rev <;> (simp only [Bool.false_eq_true, ↓reduceIte]; try omega)
    have hs3' : (tailCount rev v3 m : ℝ) - (tailCount rev v3 (2 * m - r) : ℝ) ≤
        (ε + 2 * (B : ℝ) / (M₀ : ℝ)) * (k : ℝ) := by
      dsimp only at hs3
      have h1 : (if rev then 2 * m - (r + 2 * (B * q)) else r) + B * q = m := by rw [hp3]; omega
      have h2 : (if rev then 2 * m - (r + 2 * (B * q)) else r) + 2 * (B * q) = 2 * m - r := by rw [hp3]; omega
      rw [h1, h2, hk2] at hs3; exact hs3
    have hpres3 : tailCount rev v3 (2 * m - r) = tailCount rev v2 (2 * m - r) :=
      shiftEmbed_preserves_tailCount net (a := r) (by omega) rev v2 (2 * m - r)
        (by cases rev <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega))
    have htail : (tailCount rev v2 (2 * m - r) : ℝ) ≤ (ε + 2 * (B : ℝ) / (M₀ : ℝ)) * (k : ℝ) := by
      cases rev with
      | false =>
        have hs2 := wrapExact_step_bound hε0 hε1 hB hM₀ hge (by omega) (by omega) (hH q)
          (a := 2 * r) (by omega) false v1 (hk1.symm ▸ hk)
        have hs2' : (tailCount false v2 (m + r) : ℝ) - (tailCount false v2 (2 * m) : ℝ) ≤
            (ε + 2 * (B : ℝ) / (M₀ : ℝ)) * (k : ℝ) := by
          simpa only [v2, s2, Bool.false_eq_true, ↓reduceIte, hk1,
            show 2 * r + B * q = m + r from by omega,
            show 2 * r + 2 * (B * q) = 2 * m from by omega] using hs2
        rw [tailCount_ge_len false v2 le_rfl] at hs2'
        have hmono : (tailCount false v2 (2 * m - r) : ℝ) ≤ (tailCount false v2 (m + r) : ℝ) := by
          exact_mod_cast tailCount_antitone false v2 (by omega)
        linarith
      | true =>
        have hpres2 : tailCount true v2 (2 * m - r) = tailCount true v1 (2 * m - r) :=
          shiftEmbed_preserves_tailCount net (a := 2 * r) (by omega) true v1 (2 * m - r)
            (by simp only [↓reduceIte]; omega)
        have hs1 := wrapExact_step_bound hε0 hε1 hB hM₀ hge (by omega) (by omega) (hH q)
          (a := 0) (by omega) true b hk
        have hs1' : (tailCount true v1 (m + r) : ℝ) - (tailCount true v1 (2 * m) : ℝ) ≤
            (ε + 2 * (B : ℝ) / (M₀ : ℝ)) * (k : ℝ) := by
          simp only [↓reduceIte] at hs1
          rw [show 2 * m - (0 + 2 * (B * q)) + B * q = m + r from by omega,
              show 2 * m - (0 + 2 * (B * q)) + 2 * (B * q) = 2 * m from by omega] at hs1
          exact hs1
        rw [tailCount_ge_len true v1 le_rfl] at hs1'
        have hmono : (tailCount true v1 (2 * m - r) : ℝ) ≤ (tailCount true v1 (m + r) : ℝ) := by
          exact_mod_cast tailCount_antitone true v1 (by omega)
        rw [hpres2]; linarith
    rw [hpres3] at hs3'
    have hmul : (2 * ε + 4 * (B : ℝ) / (M₀ : ℝ)) * (k : ℝ) =
        2 * ((ε + 2 * (B : ℝ) / (M₀ : ℝ)) * (k : ℝ)) := by ring
    linarith

end
