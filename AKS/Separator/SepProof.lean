module
/-
  # Separator Correctness Proof

  `separatorNet_isSeparator`: the separator from `General.lean` is a `(γ, ε)`-separator for
  `γ ≤ 1/2` (Seiferas 2009, Section 6, Lemma 2, `docs/seiferas.pdf`).

  Initial side: the full halver leaves at most `ε₀ t` of the `t` smallest values at or past `m`.
  Level `i` moves the boundary from `ℓ` to `s`, adding at most `ε₀ t` (`sepLevel_initial_step`):
  values past `ℓ` are untouched by the prefix halver, and those landing in `[s, ℓ)` number at most
  `ε₀ t` (`prefix_window_near_bound`). After `L` levels the boundary is `⌊γ · 2 m⌋` with at most
  `(L + 1) ε₀ t = ε t` displaced. The final side is symmetric, using the suffix halvers.
-/

public import AKS.Separator.General
public import AKS.Halver.Mono
public import AKS.Halver.Sorts
public import AKS.Misc.Floor

@[expose] public section


open Finset BigOperators


/-! **Displaced Count Helpers** -/


/-- Monotonicity: larger position boundary → smaller displaced count. -/
lemma displaced_boundary_mono {n : ℕ} (w : Fin n → Fin n) (B₁ B₂ threshold : ℕ)
    (h : B₁ ≤ B₂) :
    (univ.filter (fun pos : Fin n ↦ B₂ ≤ pos.val ∧ (w pos).val < threshold)).card ≤
    (univ.filter (fun pos : Fin n ↦ B₁ ≤ pos.val ∧ (w pos).val < threshold)).card :=
  card_le_card (fun pos hp ↦ by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨le_trans h hp.1, hp.2⟩)

/-- Displaced count at boundary B splits into far (≥ B₂) and near ([B, B₂)) parts. -/
lemma displaced_split {n : ℕ} (w : Fin n → Fin n) (B₁ B₂ threshold : ℕ) :
    (univ.filter (fun pos : Fin n ↦ B₁ ≤ pos.val ∧ (w pos).val < threshold)).card ≤
    (univ.filter (fun pos : Fin n ↦ B₂ ≤ pos.val ∧ (w pos).val < threshold)).card +
    (univ.filter (fun pos : Fin n ↦
      B₁ ≤ pos.val ∧ pos.val < B₂ ∧ (w pos).val < threshold)).card := by
  calc _ ≤ ((univ.filter (fun pos : Fin n ↦ B₂ ≤ pos.val ∧ (w pos).val < threshold)) ∪
            (univ.filter (fun pos : Fin n ↦
              B₁ ≤ pos.val ∧ pos.val < B₂ ∧ (w pos).val < threshold))).card := by
        apply card_le_card
        intro pos hp
        simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
        by_cases hge : B₂ ≤ pos.val
        · left; exact ⟨hge, hp.2⟩
        · right; push Not at hge; exact ⟨hp.1, hge, hp.2⟩
    _ ≤ _ := card_union_le _ _


/-- Bijectivity preserves count of elements with value ≥ threshold. -/
lemma bijection_count_val_ge {n : ℕ}
    (w : Fin n → Fin n) (hw : Function.Injective w) (thresh : ℕ) :
    (univ.filter (fun pos : Fin n ↦ thresh ≤ (w pos).val)).card =
    (univ.filter (fun pos : Fin n ↦ thresh ≤ pos.val)).card := by
  have h1 := bijection_count_val_lt w hw thresh
  have h2 := Finset.card_filter_add_card_filter_not (s := univ)
    (fun pos : Fin n ↦ (w pos).val < thresh)
  have h3 := Finset.card_filter_add_card_filter_not (s := univ)
    (fun pos : Fin n ↦ pos.val < thresh)
  have h4 : ∀ (f : Fin n → ℕ), (univ.filter (fun pos ↦ thresh ≤ f pos)).card =
      (univ.filter (fun pos ↦ ¬ f pos < thresh)).card := by
    intro f; congr 1; ext i; simp only [mem_filter, mem_univ, true_and, not_lt]
  rw [h4 (fun pos ↦ (w pos).val), h4 (fun pos ↦ pos.val)]; omega


/-! **SepFinal direction helpers** -/

/-- Monotonicity for final displaced count: larger boundary → larger count. -/
lemma displaced_final_boundary_mono {n : ℕ} (w : Fin n → Fin n)
    (B₁ B₂ thresh : ℕ) (h : B₁ ≤ B₂) :
    (univ.filter (fun pos : Fin n ↦ pos.val < B₁ ∧ thresh ≤ (w pos).val)).card ≤
    (univ.filter (fun pos : Fin n ↦ pos.val < B₂ ∧ thresh ≤ (w pos).val)).card :=
  card_le_card (fun pos hp ↦ by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 h, hp.2⟩)

/-- Final displaced count splits into far (< B₁) and near ([B₁, B₂)). -/
lemma displaced_final_split {n : ℕ} (w : Fin n → Fin n) (B₁ B₂ thresh : ℕ) :
    (univ.filter (fun pos : Fin n ↦ pos.val < B₂ ∧ thresh ≤ (w pos).val)).card ≤
    (univ.filter (fun pos : Fin n ↦ pos.val < B₁ ∧ thresh ≤ (w pos).val)).card +
    (univ.filter (fun pos : Fin n ↦
      B₁ ≤ pos.val ∧ pos.val < B₂ ∧ thresh ≤ (w pos).val)).card := by
  calc _ ≤ ((univ.filter (fun pos : Fin n ↦ pos.val < B₁ ∧ thresh ≤ (w pos).val)) ∪
            (univ.filter (fun pos : Fin n ↦
              B₁ ≤ pos.val ∧ pos.val < B₂ ∧ thresh ≤ (w pos).val))).card := by
        apply card_le_card
        intro pos hp
        simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
        by_cases hlt : pos.val < B₁
        · left; exact ⟨hlt, hp.2⟩
        · right; push Not at hlt; exact ⟨hlt, hp.1, hp.2⟩
    _ ≤ _ := card_union_le _ _



/-! **Sorted Outputs** -/

theorem sepInitial_id {α : Type*} [Fintype α] [LinearOrder α] {γ ε : ℝ} (hε : 0 ≤ ε) :
    SepInitial (id : α → α) γ ε := by
  intro γ' hγ' hγ'_le
  have hf : ⌊γ' * ↑(Fintype.card α)⌋₊ ≤ ⌊γ * ↑(Fintype.card α)⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hγ'_le (Nat.cast_nonneg _))
  have e : univ.filter (fun pos : α ↦ ⌊γ * ↑(Fintype.card α)⌋₊ ≤ rank pos ∧
      rank (id pos) < ⌊γ' * ↑(Fintype.card α)⌋₊) = ∅ :=
    filter_eq_empty_iff.mpr fun x _ ⟨h1, h2⟩ ↦ by simp only [id] at h2; omega
  show ((univ.filter _).card : ℝ) ≤ _
  rw [e, card_empty, Nat.cast_zero]
  exact mul_nonneg (mul_nonneg hε hγ') (Nat.cast_nonneg _)

theorem bitonicNetwork_exec_perm {n : ℕ} (v : Equiv.Perm (Fin n)) :
    (bitonicNetwork n).exec ⇑v = id :=
  ((bitonicNetwork_sorts n (Fin n) v).strictMono_of_injective
    ((bitonicNetwork n).exec_injective v.injective)).eq_id


/-! **One Level** -/

/-- One level moves the initial boundary from `ℓ = sepBound m T i` to `s = sepBound m T (i + 1)`,
    adding at most `ε₀ t` of the `t ≤ T` smallest values past it. -/
theorem sepLevel_initial_step {m T : ℕ} (hT : T ≤ m)
    {net : (s : ℕ) → ComparatorNetwork (2 * s)} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hnet : ∀ s, IsEpsilonHalver (net s) ε₀) (i : ℕ) (w : Fin (2 * m) → Fin (2 * m))
    (hw : Function.Injective w) {t : ℕ} (ht : t ≤ T) :
    ((univ.filter (fun pos : Fin (2 * m) ↦ sepBound m T (i + 1) ≤ pos.val ∧
        ((sepLevel (m := m) net T i).exec w pos).val < t)).card : ℝ) ≤
      (univ.filter (fun pos : Fin (2 * m) ↦ sepBound m T i ≤ pos.val ∧ (w pos).val < t)).card +
        ε₀ * t := by
  have hℓm := sepBound_le hT i
  have hsℓ := sepBound_succ_le m T i
  have h2 := sepBound_le_two_mul m T i
  have hts := ht.trans (le_sepBound m T (i + 1))
  have hε₀t := mul_nonneg hε₀ (Nat.cast_nonneg (α := ℝ) t)
  unfold sepLevel
  by_cases h : sepBound m T (i + 1) < sepBound m T i ∧ sepBound m T i ≤ m
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    set s := sepBound m T (i + 1)
    set ℓ := sepBound m T i
    have hp : 0 + ℓ ≤ 2 * m := by omega
    have hq : 2 * m - ℓ + ℓ ≤ 2 * m := by omega
    set A := ((net s).window 0 ℓ).shiftEmbed (2 * m) 0 hp
    set B := ((net s).window (2 * s - ℓ) ℓ).shiftEmbed (2 * m) (2 * m - ℓ) hq
    rw [ComparatorNetwork.exec_append A B]
    set w₁ := A.exec w
    have hfar : (univ.filter (fun pos : Fin (2 * m) ↦ ℓ ≤ pos.val ∧ (w₁ pos).val < t)).card =
        (univ.filter (fun pos : Fin (2 * m) ↦ ℓ ≤ pos.val ∧ (w pos).val < t)).card := by
      congr 1; ext pos; simp only [mem_filter, mem_univ, true_and, and_congr_right_iff]
      intro hge
      change ((((net s).window 0 ℓ).shiftEmbed (2 * m) 0 hp).exec w pos).val < t ↔ _
      rw [ComparatorNetwork.shiftEmbed_exec_outside _ _ 0 hp w pos (Or.inr (by omega))]
    have hnear : ((univ.filter (fun pos : Fin (2 * m) ↦ s ≤ pos.val ∧ pos.val < ℓ ∧
        (w₁ pos).val < t)).card : ℝ) ≤ ε₀ * t :=
      prefix_window_near_bound (net s) hε₀ (hnet s) h2 hp w hw t hts
    have hsplit : ((univ.filter (fun pos : Fin (2 * m) ↦ s ≤ pos.val ∧
        (B.exec w₁ pos).val < t)).card : ℝ) ≤
        (univ.filter (fun pos : Fin (2 * m) ↦ ℓ ≤ pos.val ∧ (w₁ pos).val < t)).card +
        (univ.filter (fun pos : Fin (2 * m) ↦ s ≤ pos.val ∧ pos.val < ℓ ∧
          (w₁ pos).val < t)).card := by
      exact_mod_cast (exec_displaced_le B w₁ s t).trans (displaced_split w₁ s ℓ t)
    rw [hfar] at hsplit
    linarith
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have e : sepBound m T (i + 1) = sepBound m T i := by omega
    rw [e]
    have : (⟨[]⟩ : ComparatorNetwork (2 * m)).exec w = w := rfl
    rw [this]
    linarith

/-- The final side of `sepLevel_initial_step`: one level moves the final boundary from
    `2 m - ℓ` to `2 m - s`, adding at most `ε₀ (2 m - th)` of the values at least `th`. -/
theorem sepLevel_final_step {m T : ℕ} (hT : T ≤ m)
    {net : (s : ℕ) → ComparatorNetwork (2 * s)} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hnet : ∀ s, IsEpsilonHalver (net s) ε₀) (i : ℕ) (w : Fin (2 * m) → Fin (2 * m))
    (hw : Function.Injective w) {th : ℕ} (ht : 2 * m - th ≤ T) :
    ((univ.filter (fun pos : Fin (2 * m) ↦ pos.val < 2 * m - sepBound m T (i + 1) ∧
        th ≤ ((sepLevel (m := m) net T i).exec w pos).val)).card : ℝ) ≤
      (univ.filter (fun pos : Fin (2 * m) ↦ pos.val < 2 * m - sepBound m T i ∧
        th ≤ (w pos).val)).card + ε₀ * (2 * m - th : ℕ) := by
  have hℓm := sepBound_le hT i
  have hsℓ := sepBound_succ_le m T i
  have h2 := sepBound_le_two_mul m T i
  have hts := ht.trans (le_sepBound m T (i + 1))
  have hε₀t := mul_nonneg hε₀ (Nat.cast_nonneg (α := ℝ) (2 * m - th))
  unfold sepLevel
  by_cases h : sepBound m T (i + 1) < sepBound m T i ∧ sepBound m T i ≤ m
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    set s := sepBound m T (i + 1)
    set ℓ := sepBound m T i
    have hp : 0 + ℓ ≤ 2 * m := by omega
    have hq : 2 * m - ℓ + ℓ ≤ 2 * m := by omega
    set A := ((net s).window 0 ℓ).shiftEmbed (2 * m) 0 hp
    set B := ((net s).window (2 * s - ℓ) ℓ).shiftEmbed (2 * m) (2 * m - ℓ) hq
    rw [ComparatorNetwork.exec_append A B]
    set w₁ := A.exec w
    have hw₁ : Function.Injective w₁ := ComparatorNetwork.exec_injective _ hw
    have hfar : (univ.filter (fun pos : Fin (2 * m) ↦ pos.val < 2 * m - ℓ ∧
        th ≤ (B.exec w₁ pos).val)).card =
        (univ.filter (fun pos : Fin (2 * m) ↦ pos.val < 2 * m - ℓ ∧ th ≤ (w₁ pos).val)).card := by
      congr 1; ext pos; simp only [mem_filter, mem_univ, true_and, and_congr_right_iff]
      intro hlt
      change th ≤ ((((net s).window (2 * s - ℓ) ℓ).shiftEmbed (2 * m) (2 * m - ℓ) hq).exec w₁
        pos).val ↔ _
      rw [ComparatorNetwork.shiftEmbed_exec_outside _ _ _ hq w₁ pos (Or.inl hlt)]
    have hnear : ((univ.filter (fun pos : Fin (2 * m) ↦ 2 * m - ℓ ≤ pos.val ∧
        pos.val < 2 * m - s ∧ th ≤ (B.exec w₁ pos).val)).card : ℝ) ≤ ε₀ * (2 * m - th : ℕ) :=
      suffix_window_near_bound (net s) hε₀ (hnet s) hsℓ h2 hq w₁ hw₁ th hts
    have hsplit : ((univ.filter (fun pos : Fin (2 * m) ↦ pos.val < 2 * m - s ∧
        th ≤ (B.exec w₁ pos).val)).card : ℝ) ≤
        (univ.filter (fun pos : Fin (2 * m) ↦ pos.val < 2 * m - ℓ ∧ th ≤ (w pos).val)).card +
        (univ.filter (fun pos : Fin (2 * m) ↦ 2 * m - ℓ ≤ pos.val ∧ pos.val < 2 * m - s ∧
          th ≤ (B.exec w₁ pos).val)).card := by
      have := displaced_final_split (B.exec w₁) (2 * m - ℓ) (2 * m - s) th
      rw [hfar] at this
      exact_mod_cast this.trans (Nat.add_le_add_right (exec_displaced_final_le A w _ th) _)
    linarith
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have e : sepBound m T (i + 1) = sepBound m T i := by omega
    rw [e]
    have : (⟨[]⟩ : ComparatorNetwork (2 * m)).exec w = w := rfl
    rw [this]
    linarith


/-! **All Levels** -/

/-- The levels after the full halver, as one network. -/
abbrev sepLevels' {m : ℕ} (net : (s : ℕ) → ComparatorNetwork (2 * s)) (T L : ℕ) :
    ComparatorNetwork (2 * m) :=
  ⟨(List.range L).flatMap fun i ↦ (sepLevel (m := m) net T i).comparators⟩

theorem sepLevels'_succ {m : ℕ} (net : (s : ℕ) → ComparatorNetwork (2 * s)) (T L : ℕ) :
    sepLevels' (m := m) net T (L + 1) =
      ⟨(sepLevels' (m := m) net T L).comparators ++ (sepLevel (m := m) net T L).comparators⟩ := by
  simp [sepLevels', List.range_succ, List.flatMap_append]

theorem sepLevels'_zero_exec {m : ℕ} (net : (s : ℕ) → ComparatorNetwork (2 * s)) (T : ℕ)
    (w : Fin (2 * m) → Fin (2 * m)) : (sepLevels' (m := m) net T 0).exec w = w := by
  simp [ComparatorNetwork.exec]

theorem sepLevels_initial {m T : ℕ} (hT : T ≤ m)
    {net : (s : ℕ) → ComparatorNetwork (2 * s)} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hnet : ∀ s, IsEpsilonHalver (net s) ε₀) {t : ℕ} (ht : t ≤ T) (L : ℕ)
    (w : Fin (2 * m) → Fin (2 * m)) (hw : Function.Injective w) :
    ((univ.filter (fun pos : Fin (2 * m) ↦ sepBound m T L ≤ pos.val ∧
        ((sepLevels' (m := m) net T L).exec w pos).val < t)).card : ℝ) ≤
      (univ.filter (fun pos : Fin (2 * m) ↦ m ≤ pos.val ∧ (w pos).val < t)).card +
        L * (ε₀ * t) := by
  induction L with
  | zero => rw [sepBound_zero hT, sepLevels'_zero_exec]; simp
  | succ L ih =>
    rw [sepLevels'_succ, ComparatorNetwork.exec_append]
    have hs := sepLevel_initial_step hT hε₀ hnet L ((sepLevels' (m := m) net T L).exec w)
      (ComparatorNetwork.exec_injective _ hw) ht
    push_cast
    linarith

theorem sepLevels_final {m T : ℕ} (hT : T ≤ m)
    {net : (s : ℕ) → ComparatorNetwork (2 * s)} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hnet : ∀ s, IsEpsilonHalver (net s) ε₀) {th : ℕ} (ht : 2 * m - th ≤ T) (L : ℕ)
    (w : Fin (2 * m) → Fin (2 * m)) (hw : Function.Injective w) :
    ((univ.filter (fun pos : Fin (2 * m) ↦ pos.val < 2 * m - sepBound m T L ∧
        th ≤ ((sepLevels' (m := m) net T L).exec w pos).val)).card : ℝ) ≤
      (univ.filter (fun pos : Fin (2 * m) ↦ pos.val < m ∧ th ≤ (w pos).val)).card +
        L * (ε₀ * (2 * m - th : ℕ)) := by
  induction L with
  | zero => rw [sepBound_zero hT, sepLevels'_zero_exec, show 2 * m - m = m by omega]; simp
  | succ L ih =>
    rw [sepLevels'_succ, ComparatorNetwork.exec_append]
    have hs := sepLevel_final_step hT hε₀ hnet L ((sepLevels' (m := m) net T L).exec w)
      (ComparatorNetwork.exec_injective _ hw) ht
    push_cast
    linarith


/-! **The Separator** -/

theorem sepTarget_le {γ : ℚ} (hγ_le : γ ≤ 1 / 2) (m : ℕ) : ⌊γ * ↑(2 * m)⌋₊ ≤ m := by
  calc ⌊γ * ↑(2 * m)⌋₊ ≤ ⌊(1 / 2 : ℚ) * ↑(2 * m)⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg _))
    _ = m := by
        rw [show (1 / 2 : ℚ) * ↑(2 * m) = ↑m by push_cast; ring]; exact Nat.floor_natCast m

theorem sepHalvers_eps {ε : ℚ} (hε : 0 < ε) (L : ℕ) :
    (0 : ℝ) ≤ ((ε / (L + 1) : ℚ) : ℝ) ∧ ((L + 1 : ℝ) * ((ε / (L + 1) : ℚ) : ℝ) = ε) := by
  constructor
  · exact_mod_cast div_nonneg hε.le (by positivity)
  · push_cast; field_simp

theorem sepChain_eq {m : ℕ} (net : (s : ℕ) → ComparatorNetwork (2 * s)) (T L : ℕ) :
    sepChain (m := m) net T L =
      ⟨(net m).comparators ++ (sepLevels' (m := m) net T L).comparators⟩ := rfl

theorem separatorNet_chain_exec {ε : ℚ} {L : ℕ} (hε : 0 < ε) {m T : ℕ}
    (v : Fin (2 * m) → Fin (2 * m)) :
    (sepChain (sepHalvers ε L hε).net T L : ComparatorNetwork (2 * m)).exec v =
      (sepLevels' (m := m) (sepHalvers ε L hε).net T L).exec
        (((sepHalvers ε L hε).net m).exec v) :=
  ComparatorNetwork.exec_append _ (sepLevels' (m := m) (sepHalvers ε L hε).net T L) v

theorem separatorNet_sepInitial (γ ε : ℚ) (L : ℕ) (hε : 0 < ε) (hγ_le : γ ≤ 1 / 2) (m : ℕ)
    (v : Equiv.Perm (Fin (2 * m))) :
    SepInitial ((separatorNet γ ε L hε m).exec v) ↑γ ↑ε := by
  unfold separatorNet
  by_cases hc : sepHalf m L ≤ ⌊γ * ↑(2 * m)⌋₊
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), separatorNet_chain_exec]
    set T := ⌊γ * ↑(2 * m)⌋₊ with hT_def
    have hTm : T ≤ m := sepTarget_le hγ_le m
    obtain ⟨hε₀, hε_eq⟩ := sepHalvers_eps hε L
    set ε₀ : ℝ := ((ε / (L + 1) : ℚ) : ℝ)
    set fam := sepHalvers ε L hε
    set w₀ := (fam.net m).exec (v : Fin (2 * m) → Fin (2 * m))
    have hw₀ : Function.Injective w₀ := ComparatorNetwork.exec_injective _ v.injective
    intro γ' hγ' hγ'_le
    have hγ0 : (0 : ℚ) ≤ γ := by exact_mod_cast hγ'.trans hγ'_le
    simp only [Fintype.card_fin, rank_fin_val]
    rw [floor_rat_real_mul_nat γ (2 * m) hγ0, ← hT_def]
    set t := ⌊γ' * ↑(2 * m)⌋₊ with ht_def
    have htT : t ≤ T := by
      rw [ht_def, hT_def, ← floor_rat_real_mul_nat γ (2 * m) hγ0]
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hγ'_le (Nat.cast_nonneg _))
    have hcount : (univ.filter (fun i : Fin (2 * m) ↦ (v i : Fin (2 * m)).val < t)).card = t := by
      rw [bijection_count_val_lt v v.injective, card_filter_val_lt (2 * m) t (by omega)]
    have hinit : ((univ.filter (fun pos : Fin (2 * m) ↦
        m ≤ pos.val ∧ (w₀ pos).val < t)).card : ℝ) ≤ ε₀ * t := by
      have h := halver_injective_initial_halved (fam.isHalver m) hε₀
        (v : Fin (2 * m) → Fin (2 * m)) v.injective t (by rw [hcount]; omega)
      simp only [hcount] at h
      exact h
    have hchain := sepLevels_initial hTm hε₀ fam.isHalver htT L w₀ hw₀
    rw [sepBound_eq hc] at hchain
    calc _ ≤ _ := hchain
      _ ≤ ε₀ * t + L * (ε₀ * t) := by linarith
      _ = ((L + 1) * ε₀) * t := by ring
      _ = ε * t := by rw [hε_eq]
      _ ≤ ε * (γ' * ↑(2 * m)) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hγ' (Nat.cast_nonneg _)))
          (by exact_mod_cast hε.le)
      _ = _ := by ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), bitonicNetwork_exec_perm]
    exact sepInitial_id (by exact_mod_cast hε.le)

theorem separatorNet_sepFinal (γ ε : ℚ) (L : ℕ) (hε : 0 < ε) (hγ_le : γ ≤ 1 / 2) (m : ℕ)
    (v : Equiv.Perm (Fin (2 * m))) :
    SepFinal ((separatorNet γ ε L hε m).exec v) ↑γ ↑ε := by
  show SepInitial (α := (Fin (2 * m))ᵒᵈ) _ _ _
  unfold separatorNet
  by_cases hc : sepHalf m L ≤ ⌊γ * ↑(2 * m)⌋₊
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), separatorNet_chain_exec]
    set T := ⌊γ * ↑(2 * m)⌋₊ with hT_def
    have hTm : T ≤ m := sepTarget_le hγ_le m
    obtain ⟨hε₀, hε_eq⟩ := sepHalvers_eps hε L
    set ε₀ : ℝ := ((ε / (L + 1) : ℚ) : ℝ)
    set fam := sepHalvers ε L hε
    set w₀ := (fam.net m).exec (v : Fin (2 * m) → Fin (2 * m))
    have hw₀ : Function.Injective w₀ := ComparatorNetwork.exec_injective _ v.injective
    set W := (sepLevels' (m := m) fam.net T L).exec w₀ with hW
    intro γ' hγ' hγ'_le
    have hγ0 : (0 : ℚ) ≤ γ := by exact_mod_cast hγ'.trans hγ'_le
    simp only [Fintype.card_orderDual, Fintype.card_fin, rank_fin_od, rank_fin_od_apply]
    rw [floor_rat_real_mul_nat γ (2 * m) hγ0, ← hT_def]
    set t := ⌊γ' * ↑(2 * m)⌋₊ with ht_def
    have htT : t ≤ T := by
      rw [ht_def, hT_def, ← floor_rat_real_mul_nat γ (2 * m) hγ0]
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hγ'_le (Nat.cast_nonneg _))
    set th := 2 * m - t with hth_def
    have hth : 2 * m - th = t := by omega
    suffices h : ((univ.filter (fun pos : Fin (2 * m) ↦
        pos.val < 2 * m - T ∧ th ≤ (W pos).val)).card : ℝ) ≤ ↑ε * γ' * ↑(2 * m) by
      refine le_of_eq_of_le ?_ h
      congr 1
      apply Finset.card_nbij' (fun a : (Fin (2 * m))ᵒᵈ ↦ (a : Fin (2 * m)))
        (fun b : Fin (2 * m) ↦ (b : (Fin (2 * m))ᵒᵈ))
      · intro a ha
        simp only [mem_coe, mem_filter, mem_univ, true_and] at ha
        have := (a : Fin (2 * m)).isLt
        have := (W (a : Fin (2 * m))).isLt
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only; omega, by dsimp only; omega⟩)
      · intro b hb
        have hbm := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        have := b.isLt
        have := (W b).isLt
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
        · show T ≤ 2 * m - 1 - b.val; omega
        · show 2 * m - 1 - (W b).val < t; omega
      all_goals intro _ _; rfl
    have hcount : (univ.filter (fun i : Fin (2 * m) ↦
        th ≤ (v i : Fin (2 * m)).val)).card = t := by
      rw [bijection_count_val_ge v v.injective, card_filter_val_ge (2 * m) th (by omega), hth]
    have hinit : ((univ.filter (fun pos : Fin (2 * m) ↦
        pos.val < m ∧ th ≤ (w₀ pos).val)).card : ℝ) ≤ ε₀ * t := by
      have h := halver_injective_final_halved (fam.isHalver m) hε₀
        (v : Fin (2 * m) → Fin (2 * m)) v.injective th (by rw [hcount]; omega)
      simp only [hcount] at h
      exact h
    have hchain := sepLevels_final hTm hε₀ fam.isHalver (show 2 * m - th ≤ T by omega) L w₀ hw₀
    rw [sepBound_eq hc, hth] at hchain
    calc _ ≤ _ := hchain
      _ ≤ ε₀ * t + L * (ε₀ * t) := by linarith
      _ = ((L + 1) * ε₀) * t := by ring
      _ = ε * t := by rw [hε_eq]
      _ ≤ ε * (γ' * ↑(2 * m)) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hγ' (Nat.cast_nonneg _)))
          (by exact_mod_cast hε.le)
      _ = _ := by ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), bitonicNetwork_exec_perm]
    exact sepInitial_id (α := (Fin (2 * m))ᵒᵈ) (by exact_mod_cast hε.le)

theorem separatorNet_isSeparator (γ ε : ℚ) (L : ℕ) (hε : 0 < ε) (hγ_le : γ ≤ 1 / 2) (m : ℕ) :
    IsSeparator (separatorNet γ ε L hε m) ↑γ ↑ε := fun v ↦
  ⟨separatorNet_sepInitial γ ε L hε hγ_le m v, separatorNet_sepFinal γ ε L hε hγ_le m v⟩

/-- The separator is an `ε`-halver: the full halver is an `ε / (L + 1)`-halver, and appending
    preserves that (`IsEpsilonHalver_append`). Below `sepSmall` it sorts. -/
theorem separatorNet_isHalver (γ ε : ℚ) (L : ℕ) (hε : 0 < ε) (m : ℕ) :
    IsEpsilonHalver (separatorNet γ ε L hε m) ↑ε := by
  unfold separatorNet
  by_cases hc : sepHalf m L ≤ ⌊γ * ↑(2 * m)⌋₊
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have hle : ((ε / (L + 1) : ℚ) : ℝ) ≤ ε := by
      exact_mod_cast div_le_self hε.le (by have : (0 : ℚ) ≤ L := Nat.cast_nonneg L; push_cast; linarith)
    rw [sepChain_eq]
    have h1 := IsEpsilonHalver_append ((sepHalvers ε L hε).isHalver m)
      (sepLevels' (m := m) (sepHalvers ε L hε).net ⌊γ * ↑(2 * m)⌋₊ L)
    have h2 := h1.mono hle
    exact h2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact ComparatorNetwork.Sorts.isEpsilonHalver (bitonicNetwork_sorts _) (by exact_mod_cast hε.le)

/-- The separator family for `γ ≤ 1/2`, with `sepLevels γ` levels. -/
def separators (γ ε : ℚ) (hγ : 0 < γ) (hε : 0 < ε)
    (hγ_le : γ ≤ 1 / 2 := by norm_num) : SeparatorFamily γ ε where
  depth := separatorDepth γ ε (sepLevels γ) hε
  net m := separatorNet γ ε (sepLevels γ) hε m
  isSeparator m := separatorNet_isSeparator γ ε (sepLevels γ) hε hγ_le m
  isHalver m := separatorNet_isHalver γ ε (sepLevels γ) hε m
  depth_le m := separatorNet_depth_le hε le_rfl (one_lt_pow_sepLevels hγ) m

end
