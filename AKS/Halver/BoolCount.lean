module
/-
  # Boolean Interval Counting and Shifted Halver Action

  Bridges the permutation-based `IsEpsilonHalver` definition (`AKS/Halver/Defs.lean`)
  to 0-1 interval counting (`subCount`) and palindromic tail counts (`tailCount`),
  giving the local midpoint bound needed for brickwork halver amplification:

  - `subCount`: count of wires in `[lo, hi)` carrying a given Boolean value
  - `IsEpsilonHalver.bool_bound`: unified 0-1 halver bound for all inputs (both `k ≤ m`
    and `k > m`, both zeros and ones)
  - `isEpsilonHalver_of_bool`: converse characterizing `IsEpsilonHalver` via `subCount`
  - `bitonicNetwork_isEpsilonHalver`: `bitonicNetwork (2 * m)` is an exact `0`-halver
  - `tailCount`: palindromic suffix/prefix counter unifying `InitialHalved` (`rev = false`)
    and `FinalHalved` (`rev = true`) into a single coordinate system
  - `shiftEmbed_preserves_tailCount`, `shiftEmbed_halver_mid`: action of a shifted
    `ε`-halver on `tailCount`
-/

public import AKS.Halver.Defs
public import AKS.Bitonic.Shrink
public import AKS.Sort.ZeroOne
public import AKS.Sort.Depth
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section


open Finset BigOperators


/-! **Interval Counting on Boolean Vectors** -/

/-- Count of wires `i ∈ [lo, hi)` with `w i = val`. -/
def subCount {n : ℕ} (w : Fin n → Bool) (val : Bool) (lo hi : ℕ) : ℕ :=
  (univ.filter fun i : Fin n ↦ lo ≤ i.val ∧ i.val < hi ∧ w i = val).card

/-- Interval counts add over adjacent subintervals `[lo, mid)` and `[mid, hi)`. -/
lemma subCount_split {n : ℕ} (w : Fin n → Bool) (val : Bool)
    {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    subCount w val lo mid + subCount w val mid hi = subCount w val lo hi := by
  unfold subCount
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ a b ↦ by omega)]
  congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
  exact ⟨by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact ⟨by omega, by omega, h⟩,
         fun ⟨_, _, h⟩ ↦ if hm : i.val < mid then .inl ⟨by omega, hm, h⟩ else .inr ⟨by omega, by omega, h⟩⟩

/-- Interval counts are monotone under interval inclusion. -/
lemma subCount_mono {n : ℕ} (w : Fin n → Bool) (val : Bool)
    {lo₁ hi₁ lo₂ hi₂ : ℕ} (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    subCount w val lo₁ hi₁ ≤ subCount w val lo₂ hi₂ :=
  Finset.card_le_card fun _ hi ↦ by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact ⟨by omega, by omega, hi.2.2⟩

/-- Empty intervals have count `0`. -/
lemma subCount_empty {n : ℕ} (w : Fin n → Bool) (val : Bool) {lo hi : ℕ} (h : hi ≤ lo) :
    subCount w val lo hi = 0 := by
  unfold subCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro _ _ ⟨_, _, _⟩; omega

/-- Zeros plus ones in `[lo, hi)` equal the interval length `hi - lo`. -/
lemma subCount_false_add_true {n : ℕ} (w : Fin n → Bool) {lo hi : ℕ}
    (h1 : lo ≤ hi) (h2 : hi ≤ n) :
    subCount w false lo hi + subCount w true lo hi = hi - lo := by
  unfold subCount
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ a b ↦ by rw [a.2.2] at b; exact Bool.false_ne_true b.2.2)]
  have hu : (univ.filter fun i : Fin n ↦ lo ≤ i.val ∧ i.val < hi ∧ w i = false) ∪
      (univ.filter fun i : Fin n ↦ lo ≤ i.val ∧ i.val < hi ∧ w i = true) =
      univ.filter fun i : Fin n ↦ lo ≤ i.val ∧ i.val < hi := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; cases w i <;> simp
  rw [hu]
  by_cases hlt : lo < hi
  · rw [Finset.card_nbij' (t := (univ : Finset (Fin (hi - lo))))
      (fun i : Fin n ↦ (⟨min (i.val - lo) (hi - lo - 1), by omega⟩ : Fin (hi - lo)))
      (fun j : Fin (hi - lo) ↦ (⟨lo + j.val, by omega⟩ : Fin n))
      (fun _ _ ↦ mem_coe.mpr (mem_univ _))
      (fun j _ ↦ by simp only [mem_coe, mem_filter, mem_univ, true_and]; omega)
      (fun i hi' ↦ by simp only [mem_coe, mem_filter, mem_univ, true_and] at hi'; exact Fin.ext (by dsimp; omega))
      (fun j _ ↦ Fin.ext (by dsimp; omega)), card_univ, Fintype.card_fin]
  · rw [Finset.filter_eq_empty_iff.mpr fun i _ ⟨_, _⟩ ↦ by omega, card_empty]; omega

/-- Total count of `true` across all wires equals `countOnes`. -/
lemma subCount_full_true {n : ℕ} (w : Fin n → Bool) :
    subCount w true 0 n = countOnes w := by
  unfold subCount countOnes; congr 1; ext i; simp only [mem_filter, mem_univ, true_and, Nat.zero_le, i.isLt]

/-- Comparator networks preserve the total count of both `false` and `true`. -/
lemma subCount_preserves {n : ℕ} (net : ComparatorNetwork n) (w : Fin n → Bool) (val : Bool) :
    subCount (net.exec w) val 0 n = subCount w val 0 n := by
  have ht : subCount (net.exec w) true 0 n = subCount w true 0 n := by
    rw [subCount_full_true, subCount_full_true]; exact network_preserves_countOnes net w
  cases val
  · have := subCount_false_add_true (net.exec w) (Nat.zero_le n) le_rfl
    have := subCount_false_add_true w (Nat.zero_le n) le_rfl; omega
  · exact ht


/-! **Boolean Halver Characterization** -/

/-- A monotone Boolean vector is a threshold indicator at its zero count. -/
lemma monotone_bool_eq_decide {n : ℕ} {w : Fin n → Bool} (hw : Monotone w) :
    ∀ i : Fin n, w i = decide (subCount w false 0 n ≤ i.val) := by
  obtain ⟨k, hlt, hge⟩ := hw.bool_pattern w
  have hk_eq : subCount w false 0 n = min k n := by
    have hset : (univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < n ∧ w i = false) =
        univ.filter fun i : Fin n ↦ i.val < min k n := by
      ext i; simp only [mem_filter, mem_univ, true_and, Nat.zero_le, i.isLt]
      exact ⟨fun hf ↦ by by_contra h; rw [hge i (by omega)] at hf; exact Bool.false_ne_true hf.symm,
             fun h ↦ hlt i (by omega)⟩
    unfold subCount; rw [hset]
    by_cases hkn : min k n < n
    · rw [show (univ.filter fun i : Fin n ↦ i.val < min k n) = Finset.Iio (⟨min k n, hkn⟩ : Fin n) from by
        ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_Iio, Fin.lt_def], Fin.card_Iio]
    · rw [show min k n = n from by omega,
        show (univ.filter fun i : Fin n ↦ i.val < n) = univ from by
          ext j; simp only [mem_filter, mem_univ, true_and, j.isLt],
        card_univ, Fintype.card_fin]
  intro i; rw [hk_eq]
  by_cases h : min k n ≤ i.val
  · rw [hge i (by omega), decide_eq_true h]
  · rw [hlt i (by omega), decide_eq_false h]

/-- Every Boolean vector factors as a threshold indicator composed with a permutation. -/
lemma bool_factor_perm {n : ℕ} (b : Fin n → Bool) :
    ∃ v : Equiv.Perm (Fin n), ∀ i : Fin n, b i = decide (subCount b false 0 n ≤ (v i).val) := by
  set v : Equiv.Perm (Fin n) := Tuple.sort b
  have hcf : subCount (b ∘ v) false 0 n = subCount b false 0 n :=
    Finset.card_nbij' (fun i ↦ v i) (fun j ↦ v.symm j)
      (fun i hi ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and, Function.comp] at hi ⊢
        exact ⟨Nat.zero_le _, (v i).isLt, hi.2.2⟩)
      (fun j hj ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and, Function.comp] at hj ⊢
        exact ⟨Nat.zero_le _, (v.symm j).isLt, by simpa only [Equiv.apply_symm_apply] using hj.2.2⟩)
      (fun _ _ ↦ by simp only [Equiv.symm_apply_apply])
      (fun _ _ ↦ by simp only [Equiv.apply_symm_apply])
  refine ⟨v.symm, fun i ↦ ?_⟩
  have h := monotone_bool_eq_decide (Tuple.monotone_sort b) (v.symm i)
  change b (v (v.symm i)) = decide (subCount (b ∘ v) false 0 n ≤ (v.symm i).val) at h
  rwa [Equiv.apply_symm_apply, hcf] at h

/-- Threshold indicator `x ↦ decide (k ≤ x.val)` is monotone. -/
lemma monotone_decide_le (n k : ℕ) :
    Monotone (fun x : Fin n ↦ decide (k ≤ x.val)) := fun a b hab ↦ by
  by_cases h : k ≤ a.val
  · simp only [decide_eq_true h, decide_eq_true (le_trans h hab), le_refl]
  · simp only [decide_eq_false h, Bool.false_le]

/-- `IsEpsilonHalver` on Boolean inputs: zeros in `[m, 2m)` when `k ≤ m`. -/
theorem IsEpsilonHalver.bool_false_le {m : ℕ} {net : ComparatorNetwork (2 * m)} {ε : ℝ}
    (h : IsEpsilonHalver net ε) (b : Fin (2 * m) → Bool) (hk : subCount b false 0 (2 * m) ≤ m) :
    (subCount (net.exec b) false m (2 * m) : ℝ) ≤ ε * (subCount b false 0 (2 * m) : ℝ) := by
  obtain ⟨v, hv⟩ := bool_factor_perm b
  set k := subCount b false 0 (2 * m)
  have hcomm := net.exec_comp_monotone (monotone_decide_le (2 * m) k) (v : Fin (2 * m) → Fin (2 * m))
  have hb_eq : (fun x : Fin (2 * m) ↦ decide (k ≤ x.val)) ∘ (v : Fin (2 * m) → Fin (2 * m)) = b :=
    funext fun i ↦ (hv i).symm
  rw [hb_eq] at hcomm
  have hinit := (h v).1 k (by simp only [Fintype.card_fin]; omega)
  simp only [Fintype.card_fin, show 2 * m / 2 = m from by omega, rank_fin_val] at hinit
  have hcard : subCount (net.exec b) false m (2 * m) =
      (univ.filter fun i : Fin (2 * m) ↦ m ≤ i.val ∧ (net.exec (v : Fin (2 * m) → Fin (2 * m)) i).val < k).card := by
    unfold subCount; congr 1; ext i
    simp only [mem_filter, mem_univ, true_and, i.isLt, ← congr_fun hcomm i, Function.comp,
      decide_eq_false_iff_not, not_le]
  rw [hcard]; exact hinit

/-- `IsEpsilonHalver` on Boolean inputs: ones in `[0, m)` when `k ≤ m`. -/
theorem IsEpsilonHalver.bool_true_le {m : ℕ} {net : ComparatorNetwork (2 * m)} {ε : ℝ}
    (h : IsEpsilonHalver net ε) (b : Fin (2 * m) → Bool) (hk : subCount b true 0 (2 * m) ≤ m) :
    (subCount (net.exec b) true 0 m : ℝ) ≤ ε * (subCount b true 0 (2 * m) : ℝ) := by
  obtain ⟨v, hv⟩ := bool_factor_perm b
  set k := subCount b true 0 (2 * m)
  have hcf : subCount b false 0 (2 * m) = 2 * m - k := by
    have := subCount_false_add_true b (Nat.zero_le (2 * m)) le_rfl; omega
  have hcomm := net.exec_comp_monotone (monotone_decide_le (2 * m) (subCount b false 0 (2 * m)))
    (v : Fin (2 * m) → Fin (2 * m))
  have hb_eq : (fun x : Fin (2 * m) ↦ decide (subCount b false 0 (2 * m) ≤ x.val)) ∘
      (v : Fin (2 * m) → Fin (2 * m)) = b := funext fun i ↦ (hv i).symm
  rw [hb_eq] at hcomm
  have hcard : subCount (net.exec b) true 0 m =
      (univ.filter fun i : Fin (2 * m) ↦ i.val < m ∧
        2 * m - k ≤ (net.exec (v : Fin (2 * m) → Fin (2 * m)) i).val).card := by
    unfold subCount; congr 1; ext i
    simp only [mem_filter, mem_univ, true_and, Nat.zero_le, ← congr_fun hcomm i, Function.comp,
      decide_eq_true_eq, hcf]
  rw [hcard]
  exact (h v).2.val_bound k hk

/-- Unified Boolean bound for all inputs `b` (both `k ≤ m` and `k > m`, both zeros and ones).
    When `k ≤ m` the first branch `ε · k` holds directly; when `k > m` the complementary
    count `2m - k < m` is bounded by `ε · (2m - k)`, yielding `(1 - ε) · k - (1 - 2ε) · m`. -/
theorem IsEpsilonHalver.bool_bound {m : ℕ} {net : ComparatorNetwork (2 * m)} {ε : ℝ}
    (h : IsEpsilonHalver net ε) (rev : Bool) (b : Fin (2 * m) → Bool) :
    ((if rev then subCount (net.exec b) true 0 m else subCount (net.exec b) false m (2 * m) : ℕ) : ℝ) ≤
      max (ε * (subCount b rev 0 (2 * m) : ℝ))
          ((1 - ε) * (subCount b rev 0 (2 * m) : ℝ) - (1 - 2 * ε) * (m : ℝ)) := by
  have hsum := subCount_false_add_true b (Nat.zero_le (2 * m)) le_rfl
  have htot : (subCount b false 0 (2 * m) : ℝ) + (subCount b true 0 (2 * m) : ℝ) = 2 * (m : ℝ) := by
    exact_mod_cast (by omega : subCount b false 0 (2 * m) + subCount b true 0 (2 * m) = 2 * m)
  cases rev with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hk : subCount b false 0 (2 * m) ≤ m
    · exact le_max_of_le_left (h.bool_false_le b hk)
    · apply le_max_of_le_right
      have ht := h.bool_true_le b (by omega)
      have h1 : (subCount (net.exec b) false 0 m : ℝ) + (subCount (net.exec b) true 0 m : ℝ) = (m : ℝ) := by
        exact_mod_cast subCount_false_add_true (net.exec b) (Nat.zero_le m) (by omega)
      have h2 : (subCount (net.exec b) false 0 m : ℝ) + (subCount (net.exec b) false m (2 * m) : ℝ) =
          (subCount b false 0 (2 * m) : ℝ) := by
        have := subCount_split (net.exec b) false (Nat.zero_le m) (by omega : m ≤ 2 * m)
        rw [subCount_preserves] at this; exact_mod_cast this
      rw [show (subCount b true 0 (2 * m) : ℝ) = 2 * (m : ℝ) - (subCount b false 0 (2 * m) : ℝ) by linarith] at ht
      linarith
  | true =>
    simp only [↓reduceIte]
    by_cases hk : subCount b true 0 (2 * m) ≤ m
    · exact le_max_of_le_left (h.bool_true_le b hk)
    · apply le_max_of_le_right
      have hf := h.bool_false_le b (by omega)
      have h1 : (subCount (net.exec b) false m (2 * m) : ℝ) + (subCount (net.exec b) true m (2 * m) : ℝ) = (m : ℝ) := by
        have := subCount_false_add_true (net.exec b) (by omega : m ≤ 2 * m) le_rfl
        rw [show 2 * m - m = m from by omega] at this; exact_mod_cast this
      have h2 : (subCount (net.exec b) true 0 m : ℝ) + (subCount (net.exec b) true m (2 * m) : ℝ) =
          (subCount b true 0 (2 * m) : ℝ) := by
        have := subCount_split (net.exec b) true (Nat.zero_le m) (by omega : m ≤ 2 * m)
        rw [subCount_preserves] at this; exact_mod_cast this
      rw [show (subCount b false 0 (2 * m) : ℝ) = 2 * (m : ℝ) - (subCount b true 0 (2 * m) : ℝ) by linarith] at hf
      linarith

/-- Permuting a threshold indicator `x ↦ decide (t ≤ x.val)` preserves its zero count `t`. -/
lemma subCount_decide_comp_perm {n : ℕ} (v : Equiv.Perm (Fin n)) {t : ℕ} (ht : t ≤ n) :
    subCount ((fun x : Fin n ↦ decide (t ≤ x.val)) ∘ (v : Fin n → Fin n)) false 0 n = t := by
  unfold subCount
  have hbij : (univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < n ∧
      ((fun x : Fin n ↦ decide (t ≤ x.val)) ∘ (v : Fin n → Fin n)) i = false).card =
      (univ.filter fun x : Fin n ↦ x.val < t).card :=
    Finset.card_nbij' (fun i ↦ v i) (fun x ↦ v.symm x)
      (fun i hi ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and, Function.comp, decide_eq_false_iff_not, not_le] at hi ⊢
        exact hi.2.2)
      (fun x hx ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and, Function.comp, decide_eq_false_iff_not,
          not_le, Equiv.apply_symm_apply] at hx ⊢
        exact ⟨Nat.zero_le _, (v.symm x).isLt, hx⟩)
      (fun _ _ ↦ by simp only [Equiv.symm_apply_apply])
      (fun _ _ ↦ by simp only [Equiv.apply_symm_apply])
  rw [hbij]
  by_cases htn : t = n
  · subst htn
    rw [show (univ.filter fun x : Fin t ↦ x.val < t) = univ from by
      ext x; simp only [mem_filter, mem_univ, true_and, x.isLt], card_univ, Fintype.card_fin]
  · rw [show (univ.filter fun x : Fin n ↦ x.val < t) = Finset.Iio (⟨t, by omega⟩ : Fin n) from by
      ext x; simp only [mem_filter, mem_univ, true_and, Finset.mem_Iio, Fin.lt_def], Fin.card_Iio]

/-- Converse: Boolean bounds on `subCount` imply `IsEpsilonHalver` for all permutations. -/
theorem isEpsilonHalver_of_bool {m : ℕ} {net : ComparatorNetwork (2 * m)} {ε : ℝ}
    (hboth : ∀ (rev : Bool) (b : Fin (2 * m) → Bool), subCount b rev 0 (2 * m) ≤ m →
      ((if rev then subCount (net.exec b) true 0 m else subCount (net.exec b) false m (2 * m) : ℕ) : ℝ) ≤
        ε * (subCount b rev 0 (2 * m) : ℝ)) :
    IsEpsilonHalver net ε := by
  intro v; constructor
  · intro k hk
    simp only [Fintype.card_fin, show 2 * m / 2 = m from by omega, rank_fin_val] at hk ⊢
    set b : Fin (2 * m) → Bool := (fun x : Fin (2 * m) ↦ decide (k ≤ x.val)) ∘ (v : Fin (2 * m) → Fin (2 * m))
    have hcomm := net.exec_comp_monotone (monotone_decide_le (2 * m) k) (v : Fin (2 * m) → Fin (2 * m))
    have hcf : subCount b false 0 (2 * m) = k := subCount_decide_comp_perm v (by omega)
    have hcard : (univ.filter fun i : Fin (2 * m) ↦
          m ≤ i.val ∧ (net.exec (v : Fin (2 * m) → Fin (2 * m)) i).val < k).card =
        subCount (net.exec b) false m (2 * m) := by
      unfold subCount; congr 1; ext i
      simp only [mem_filter, mem_univ, true_and, i.isLt, b, ← congr_fun hcomm i, Function.comp,
        decide_eq_false_iff_not, not_le]
    rw [hcard, ← hcf]
    simpa only [Bool.false_eq_true, ↓reduceIte] using hboth false b (by omega)
  · intro k hk
    simp only [Fintype.card_orderDual, Fintype.card_fin, show 2 * m / 2 = m from by omega] at hk ⊢
    set w : Fin (2 * m) → Fin (2 * m) := net.exec (v : Fin (2 * m) → Fin (2 * m))
    set b : Fin (2 * m) → Bool := (fun x : Fin (2 * m) ↦ decide (2 * m - k ≤ x.val)) ∘ (v : Fin (2 * m) → Fin (2 * m))
    have hcomm := net.exec_comp_monotone (monotone_decide_le (2 * m) (2 * m - k)) (v : Fin (2 * m) → Fin (2 * m))
    have hcf : subCount b false 0 (2 * m) = 2 * m - k := subCount_decide_comp_perm v (by omega)
    have hco : subCount b true 0 (2 * m) = k := by
      have := subCount_false_add_true b (Nat.zero_le (2 * m)) le_rfl; omega
    have hcard : (univ.filter fun pos : (Fin (2 * m))ᵒᵈ ↦
          m ≤ @rank (Fin (2 * m))ᵒᵈ _ _ pos ∧ @rank (Fin (2 * m))ᵒᵈ _ _ (w pos) < k).card =
        subCount (net.exec b) true 0 m := by
      unfold subCount
      apply Finset.card_nbij' (fun x : (Fin (2 * m))ᵒᵈ ↦ OrderDual.ofDual x)
        (fun x : Fin (2 * m) ↦ OrderDual.toDual x)
      · intro x hx
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
        have hr1 : @rank (Fin (2 * m))ᵒᵈ _ _ x = 2 * m - 1 - (OrderDual.ofDual x).val := rank_fin_od x
        have hr2 : @rank (Fin (2 * m))ᵒᵈ _ _ (w x) = 2 * m - 1 - (w (OrderDual.ofDual x)).val := rank_fin_od (w x)
        rw [hr1] at hx; rw [hr2] at hx
        have hxlt := (OrderDual.ofDual x).isLt; have hwlt := (w (OrderDual.ofDual x)).isLt
        refine ⟨Nat.zero_le _, by omega, ?_⟩
        rw [← congr_fun hcomm (OrderDual.ofDual x)]
        simp only [Function.comp, decide_eq_true_eq]
        change 2 * m - k ≤ (w (OrderDual.ofDual x)).val; omega
      · intro x hx
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
        rw [← congr_fun hcomm x] at hx
        simp only [Function.comp, decide_eq_true_eq] at hx
        change 0 ≤ x.val ∧ x.val < m ∧ 2 * m - k ≤ (w x).val at hx
        have hwlt := (w x).isLt
        exact ⟨by show m ≤ @rank (Fin (2 * m))ᵒᵈ _ _ (OrderDual.toDual x); rw [rank_fin_od_val]; omega,
               by show @rank (Fin (2 * m))ᵒᵈ _ _ (OrderDual.toDual (w x)) < k; rw [rank_fin_od_val]; omega⟩
      · intro _ _; rfl
      · intro _ _; rfl
    change ((univ.filter fun pos : (Fin (2 * m))ᵒᵈ ↦
        m ≤ @rank (Fin (2 * m))ᵒᵈ _ _ pos ∧ @rank (Fin (2 * m))ᵒᵈ _ _ (w pos) < k).card : ℝ) ≤ ε * k
    rw [hcard, ← hco]
    simpa only [↓reduceIte] using hboth true b (by omega)

/-- `bitonicNetwork (2 * m)` is an exact `0`-halver. -/
theorem bitonicNetwork_isEpsilonHalver (m : ℕ) :
    IsEpsilonHalver (bitonicNetwork (2 * m)) 0 := by
  apply isEpsilonHalver_of_bool
  intro rev b hk
  have hmono := monotone_bool_eq_decide (bitonicNetwork_sorts (2 * m) Bool b)
  rw [subCount_preserves] at hmono
  cases rev with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
    have h0 : subCount ((bitonicNetwork (2 * m)).exec b) false m (2 * m) = 0 := by
      unfold subCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨hm, _, hf⟩; rw [hmono i, decide_eq_false_iff_not] at hf; omega
    rw [h0, Nat.cast_zero]
  | true =>
    simp only [↓reduceIte, zero_mul]
    have hcf : m ≤ subCount b false 0 (2 * m) := by
      have := subCount_false_add_true b (Nat.zero_le (2 * m)) le_rfl; omega
    have h0 : subCount ((bitonicNetwork (2 * m)).exec b) true 0 m = 0 := by
      unfold subCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨_, hm, ht⟩; rw [hmono i, decide_eq_true_eq] at ht; omega
    rw [h0, Nat.cast_zero]


/-! **Palindromic Tail Counts & Shifted Halver Action** -/

/-- Palindromic tail counter: `rev = false` counts zeros in `[pos, n)`;
    `rev = true` counts ones in `[0, n - pos)`. Because brickwork passes are
    palindromic, both `InitialHalved` and `FinalHalved` obey the exact same
    recurrence in `tailCount` coordinates. -/
def tailCount {n : ℕ} (rev : Bool) (w : Fin n → Bool) (pos : ℕ) : ℕ :=
  if rev then subCount w true 0 (n - pos) else subCount w false pos n

/-- `tailCount` is antitone in `pos`. -/
lemma tailCount_antitone {n : ℕ} (rev : Bool) (w : Fin n → Bool) {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    tailCount rev w p₂ ≤ tailCount rev w p₁ := by
  unfold tailCount; cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact subCount_mono w false h le_rfl
  · exact subCount_mono w true le_rfl (by omega)

/-- At `pos = 0`, `tailCount` equals the total count of `rev` across all wires. -/
lemma tailCount_zero {n : ℕ} (rev : Bool) (w : Fin n → Bool) :
    tailCount rev w 0 = subCount w rev 0 n := by
  cases rev <;> simp only [tailCount, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]

/-- At `pos ≥ n`, `tailCount` vanishes. -/
lemma tailCount_ge_len {n : ℕ} (rev : Bool) (w : Fin n → Bool) {pos : ℕ} (h : n ≤ pos) :
    tailCount rev w pos = 0 := by
  cases rev <;> simp only [tailCount, Bool.false_eq_true, ↓reduceIte]
  · exact subCount_empty w false h
  · exact subCount_empty w true (by omega)

/-- Inside the shifted window `[a, a + len)`, `subCount` agrees with local execution. -/
lemma subCount_shiftEmbed_local {n a len : ℕ} (net : ComparatorNetwork len)
    (h : a + len ≤ n) (v : Fin n → Bool) (val : Bool) (lo hi : ℕ) (hhi : hi ≤ len) :
    subCount ((net.shiftEmbed n a h).exec v) val (a + lo) (a + hi) =
      subCount (net.exec fun j : Fin len ↦ v ⟨a + j.val, by omega⟩) val lo hi := by
  by_cases hlen : len = 0
  · subst hlen; have : hi = 0 := by omega
    subst this; rw [subCount_empty _ _ (by omega), subCount_empty _ _ (by omega)]
  · unfold subCount
    exact Finset.card_nbij' (fun i ↦ ⟨min (i.val - a) (len - 1), by omega⟩) (fun j ↦ ⟨a + j.val, by omega⟩)
      (fun i hi' ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hi' ⊢
        have hmin : min (i.val - a) (len - 1) = i.val - a := by omega
        have h1 := ComparatorNetwork.shiftEmbed_exec_inside net n a h v ⟨i.val - a, by omega⟩
        have heq : (⟨a + (i.val - a), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [heq] at h1
        refine ⟨by omega, by omega, ?_⟩
        have hfin : (⟨min (i.val - a) (len - 1), by omega⟩ : Fin len) = ⟨i.val - a, by omega⟩ := Fin.ext hmin
        rw [hfin]; exact h1.symm.trans hi'.2.2)
      (fun j hj ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
        exact ⟨by omega, by omega, (ComparatorNetwork.shiftEmbed_exec_inside net n a h v j).trans hj.2.2⟩)
      (fun i hi' ↦ by simp only [mem_coe, mem_filter, mem_univ, true_and] at hi'; exact Fin.ext (by dsimp; omega))
      (fun j _ ↦ Fin.ext (by dsimp; omega))

/-- Outside the shifted window `[a, a + len)`, `subCount` is unchanged. -/
lemma subCount_shiftEmbed_outside {n a len : ℕ} (net : ComparatorNetwork len)
    (h : a + len ≤ n) (v : Fin n → Bool) (val : Bool) {lo hi : ℕ}
    (hdisj : hi ≤ a ∨ a + len ≤ lo) :
    subCount ((net.shiftEmbed n a h).exec v) val lo hi = subCount v val lo hi := by
  unfold subCount; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
  have hout := ComparatorNetwork.shiftEmbed_exec_outside net n a h v i
  constructor <;> (intro ⟨h1, h2, h3⟩; refine ⟨h1, h2, ?_⟩)
  · rw [← hout (by omega)]; exact h3
  · rw [hout (by omega)]; exact h3

/-- A shifted network preserves `tailCount` at every boundary outside its window. -/
lemma shiftEmbed_preserves_tailCount {n a len : ℕ} (net : ComparatorNetwork len)
    (h : a + len ≤ n) (rev : Bool) (v : Fin n → Bool) (pos : ℕ)
    (hpos : if rev then pos ≤ n - (a + len) ∨ n - a ≤ pos else pos ≤ a ∨ a + len ≤ pos) :
    tailCount rev ((net.shiftEmbed n a h).exec v) pos = tailCount rev v pos := by
  set w := (net.shiftEmbed n a h).exec v
  have hmid : ∀ val, subCount w val a (a + len) = subCount v val a (a + len) := by
    intro val
    have h1 := subCount_shiftEmbed_local net h v val 0 len le_rfl
    have h2 : subCount v val a (a + len) = subCount (fun j : Fin len ↦ v ⟨a + j.val, by omega⟩) val 0 len := by
      simpa only [ComparatorNetwork.exec, ComparatorNetwork.shiftEmbed, List.map_nil, List.foldl_nil,
        Nat.add_zero] using
        subCount_shiftEmbed_local (⟨[]⟩ : ComparatorNetwork len) h v val 0 len le_rfl
    simp only [Nat.add_zero] at h1
    rw [h1, subCount_preserves, ← h2]
  cases rev with
  | false =>
    simp only [tailCount, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
    rcases hpos with hle | hge
    · rw [← subCount_split w false hle (by omega : a ≤ n),
          ← subCount_split w false (by omega : a ≤ a + len) h,
          ← subCount_split v false hle (by omega : a ≤ n),
          ← subCount_split v false (by omega : a ≤ a + len) h,
          subCount_shiftEmbed_outside net h v false (Or.inl le_rfl), hmid false,
          subCount_shiftEmbed_outside net h v false (Or.inr le_rfl)]
    · exact subCount_shiftEmbed_outside net h v false (Or.inr hge)
  | true =>
    simp only [tailCount, ↓reduceIte] at hpos ⊢
    rcases hpos with hle | hge
    · have ha : a + len ≤ n - pos := by omega
      rw [← subCount_split w true (Nat.zero_le (a + len)) ha,
          ← subCount_split w true (Nat.zero_le a) (by omega : a ≤ a + len),
          ← subCount_split v true (Nat.zero_le (a + len)) ha,
          ← subCount_split v true (Nat.zero_le a) (by omega : a ≤ a + len),
          subCount_shiftEmbed_outside net h v true (Or.inl le_rfl), hmid true,
          subCount_shiftEmbed_outside net h v true (Or.inr le_rfl)]
    · exact subCount_shiftEmbed_outside net h v true (Or.inl (by omega))

/-- Core midpoint bound for a single shifted `ε`-halver on `[a, a + 2 * b)` in
    palindromic `tailCount` coordinates. -/
theorem shiftEmbed_halver_mid {n a b : ℕ} {net : ComparatorNetwork (2 * b)} {ε : ℝ}
    (hnet : IsEpsilonHalver net ε) (h : a + 2 * b ≤ n) (rev : Bool) (v : Fin n → Bool) :
    let p := if rev then n - (a + 2 * b) else a
    let w := (net.shiftEmbed n a h).exec v
    (tailCount rev w (p + b) : ℝ) ≤
      max (ε * (tailCount rev v p : ℝ) + (1 - ε) * (tailCount rev v (p + 2 * b) : ℝ))
          ((1 - ε) * (tailCount rev v p : ℝ) + ε * (tailCount rev v (p + 2 * b) : ℝ) -
            (1 - 2 * ε) * (b : ℝ)) := by
  intro p w
  set loc : Fin (2 * b) → Bool := fun j ↦ v ⟨a + j.val, by omega⟩
  have hbd := hnet.bool_bound rev loc
  have hloc_tot : subCount loc rev 0 (2 * b) = subCount v rev a (a + 2 * b) := by
    simpa only [ComparatorNetwork.exec, ComparatorNetwork.shiftEmbed, List.map_nil, List.foldl_nil,
      Nat.add_zero] using
      (subCount_shiftEmbed_local (⟨[]⟩ : ComparatorNetwork (2 * b)) h v rev 0 (2 * b) le_rfl).symm
  cases rev with
  | false =>
    simp only [p, Bool.false_eq_true, ↓reduceIte] at hbd ⊢
    have h1 : subCount v false a (a + 2 * b) + tailCount false v (a + 2 * b) = tailCount false v a :=
      subCount_split v false (by omega) h
    have h2 : subCount (net.exec loc) false b (2 * b) + tailCount false w (a + 2 * b) =
        tailCount false w (a + b) := by
      rw [(subCount_shiftEmbed_local net h v false b (2 * b) le_rfl).symm]
      exact subCount_split w false (by omega) h
    have hpres : tailCount false w (a + 2 * b) = tailCount false v (a + 2 * b) :=
      shiftEmbed_preserves_tailCount net h false v (a + 2 * b) (Or.inr le_rfl)
    rw [hloc_tot] at hbd; rw [hpres] at h2
    have h1r : (subCount v false a (a + 2 * b) : ℝ) =
        (tailCount false v a : ℝ) - (tailCount false v (a + 2 * b) : ℝ) := by
      have : (subCount v false a (a + 2 * b) : ℝ) + (tailCount false v (a + 2 * b) : ℝ) =
          (tailCount false v a : ℝ) := by exact_mod_cast h1
      linarith
    have h2r : (subCount (net.exec loc) false b (2 * b) : ℝ) + (tailCount false v (a + 2 * b) : ℝ) =
        (tailCount false w (a + b) : ℝ) := by exact_mod_cast h2
    rw [h1r] at hbd
    rcases le_max_iff.mp hbd with ha | hb
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  | true =>
    simp only [p, ↓reduceIte] at hbd ⊢
    rw [show n - (a + 2 * b) + b = n - (a + b) from by omega,
        show n - (a + 2 * b) + 2 * b = n - a from by omega]
    have h1 : tailCount true v (n - a) + subCount v true a (a + 2 * b) = tailCount true v (n - (a + 2 * b)) := by
      simpa only [tailCount, ↓reduceIte, show n - (n - a) = a from by omega,
        show n - (n - (a + 2 * b)) = a + 2 * b from by omega] using
        subCount_split v true (Nat.zero_le a) (by omega : a ≤ a + 2 * b)
    have h2 : tailCount true w (n - a) + subCount (net.exec loc) true 0 b = tailCount true w (n - (a + b)) := by
      have hloc_l := (subCount_shiftEmbed_local net h v true 0 b (by omega)).symm
      simp only [Nat.add_zero] at hloc_l; rw [hloc_l]
      simpa only [tailCount, ↓reduceIte, show n - (n - a) = a from by omega,
        show n - (n - (a + b)) = a + b from by omega] using
        subCount_split w true (Nat.zero_le a) (by omega : a ≤ a + b)
    have hpres : tailCount true w (n - a) = tailCount true v (n - a) :=
      shiftEmbed_preserves_tailCount net h true v (n - a) (Or.inr le_rfl)
    rw [hloc_tot] at hbd; rw [hpres] at h2
    have h1r : (subCount v true a (a + 2 * b) : ℝ) =
        (tailCount true v (n - (a + 2 * b)) : ℝ) - (tailCount true v (n - a) : ℝ) := by
      have : (tailCount true v (n - a) : ℝ) + (subCount v true a (a + 2 * b) : ℝ) =
          (tailCount true v (n - (a + 2 * b)) : ℝ) := by exact_mod_cast h1
      linarith
    have h2r : (tailCount true v (n - a) : ℝ) + (subCount (net.exec loc) true 0 b : ℝ) =
        (tailCount true w (n - (a + b)) : ℝ) := by exact_mod_cast h2
    rw [h1r] at hbd
    rcases le_max_iff.mp hbd with ha | hb
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)

end
