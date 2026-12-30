module
/-
  # General Separator Family by Halving Prefixes and Suffixes

  Builds a `(γ, ε)`-separator on `2 m` wires from `ε₀`-halvers, following Seiferas (2009),
  Section 6, Lemma 2 (`docs/seiferas.pdf`), adapted so that no two halvers of a level share a wire:
  1. **Initial halving:** a halver on all `2 m` wires leaves the boundary at `m`.
  2. **Levels:** level `i` halves the prefix `[0, ℓ)` and the suffix `[2 m - ℓ, 2 m)`, where
     `ℓ = sepBound m T i` is the current boundary, moving it to `s = sepBound m T (i + 1)`:
     `⌈m / 2^(i+1)⌉`, never below the target `T = ⌊γ · 2 m⌋`. Since `ℓ ≤ m`, the prefix and suffix
     are disjoint, so each level costs one halver depth. A length `ℓ` below `2 s` uses a halver on
     `2 s` wires cut down to `ℓ` (`WindowStep.lean`).

  After `L` levels the boundary is `T` once `⌈m / 2^L⌉ ≤ T`, which holds for all `m` past
  `sepSmall γ L` when `2^(L+1) γ > 1`. Below that the separator sorts instead.

  Seiferas halves prefixes of length `2^k ⌊γ n⌋`; rounding then forces an extra level whose prefix
  and suffix overlap, ten halver depths instead of nine at `γ = 1/256`.
-/

public import AKS.Separator.FromHalver
public import AKS.Separator.WindowStep
public import AKS.Halver.LPSFamily
public import AKS.Sort.Displaced
public import AKS.Bitonic.Depth
public import AKS.Bitonic.Shrink

@[expose] public section


/-! **Boundaries** -/

/-- `⌈m / 2^i⌉`, by halving `i` times and rounding up. -/
def sepHalf (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => (sepHalf m i + 1) / 2

theorem sepHalf_zero (m : ℕ) : sepHalf m 0 = m := rfl

theorem sepHalf_succ (m i : ℕ) : sepHalf m (i + 1) = (sepHalf m i + 1) / 2 := rfl

theorem sepHalf_succ' (m i : ℕ) : sepHalf m (i + 1) = sepHalf ((m + 1) / 2) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sepHalf_succ, ih, sepHalf_succ]

theorem sepHalf_succ_le (m i : ℕ) : sepHalf m (i + 1) ≤ sepHalf m i := by
  rw [sepHalf_succ]; omega

theorem sepHalf_le_two_mul (m i : ℕ) : sepHalf m i ≤ 2 * sepHalf m (i + 1) := by
  rw [sepHalf_succ]; omega

theorem sepHalf_le (m i : ℕ) : sepHalf m i ≤ m := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (sepHalf_succ_le m i).trans ih

/-- `2^i (⌈m / 2^i⌉ - 1) < m` when `m > 0`. -/
theorem pow_mul_sepHalf_lt (m i : ℕ) (hm : 0 < m) : 2 ^ i * (sepHalf m i - 1) < m := by
  induction i with
  | zero => rw [pow_zero, one_mul, sepHalf_zero]; omega
  | succ i ih =>
    have h : 2 * (sepHalf m (i + 1) - 1) ≤ sepHalf m i - 1 := by rw [sepHalf_succ]; omega
    calc 2 ^ (i + 1) * (sepHalf m (i + 1) - 1) = 2 ^ i * (2 * (sepHalf m (i + 1) - 1)) := by
          ring
      _ ≤ 2 ^ i * (sepHalf m i - 1) := Nat.mul_le_mul_left _ h
      _ < m := ih

/-- The boundary after `i` levels: `⌈m / 2^i⌉`, but never below the target `T`. -/
def sepBound (m T i : ℕ) : ℕ := max T (sepHalf m i)

theorem sepBound_zero {m T : ℕ} (hT : T ≤ m) : sepBound m T 0 = m := by
  unfold sepBound; rw [sepHalf_zero]; omega

theorem le_sepBound (m T i : ℕ) : T ≤ sepBound m T i := le_max_left _ _

theorem sepBound_le {m T : ℕ} (hT : T ≤ m) (i : ℕ) : sepBound m T i ≤ m :=
  max_le hT (sepHalf_le m i)

theorem sepBound_succ_le (m T i : ℕ) : sepBound m T (i + 1) ≤ sepBound m T i :=
  max_le_max le_rfl (sepHalf_succ_le m i)

theorem sepBound_le_two_mul (m T i : ℕ) : sepBound m T i ≤ 2 * sepBound m T (i + 1) := by
  unfold sepBound; have := sepHalf_le_two_mul m i; omega

theorem sepBound_eq {m T i : ℕ} (h : sepHalf m i ≤ T) : sepBound m T i = T := max_eq_left h


/-! **The Network** -/

/-- Level `i`: halve the prefix `[0, ℓ)` and the suffix `[2 m - ℓ, 2 m)`, where
    `ℓ = sepBound m T i`, splitting at `s = sepBound m T (i + 1)` from each end, with the halver
    on `2 s` wires cut down to `ℓ`. Empty once the boundary has stopped moving. -/
def sepLevel {m : ℕ} (net : (s : ℕ) → ComparatorNetwork (2 * s)) (T i : ℕ) :
    ComparatorNetwork (2 * m) :=
  if h : sepBound m T (i + 1) < sepBound m T i ∧ sepBound m T i ≤ m then
    ⟨(((net (sepBound m T (i + 1))).window 0 (sepBound m T i)).shiftEmbed (2 * m) 0
        (by omega)).comparators ++
      (((net (sepBound m T (i + 1))).window (2 * sepBound m T (i + 1) - sepBound m T i)
        (sepBound m T i)).shiftEmbed (2 * m) (2 * m - sepBound m T i) (by omega)).comparators⟩
  else ⟨[]⟩

/-- A halver on all `2 m` wires, then levels `0, …, L - 1`. -/
def sepChain {m : ℕ} (net : (s : ℕ) → ComparatorNetwork (2 * s)) (T L : ℕ) :
    ComparatorNetwork (2 * m) :=
  ⟨(net m).comparators ++ (List.range L).flatMap fun i ↦ (sepLevel (m := m) net T i).comparators⟩

/-- The halvers of a separator with `L` levels: each boundary is reached through `L + 1` of them,
    so each gets error `ε / (L + 1)`. -/
def sepHalvers (ε : ℚ) (L : ℕ) (hε : 0 < ε) : HalverFamily (ε / (L + 1)) :=
  LPS.halversAt (ε / (L + 1)) (by positivity)

/-- The separator on `2 m` wires with `L` levels: the chain when `⌈m / 2^L⌉ ≤ ⌊γ · 2 m⌋`, so that
    the levels reach the target boundary, and a sorting network otherwise. -/
def separatorNet (γ ε : ℚ) (L : ℕ) (hε : 0 < ε) (m : ℕ) : ComparatorNetwork (2 * m) :=
  if sepHalf m L ≤ ⌊γ * ↑(2 * m)⌋₊ then sepChain (sepHalvers ε L hε).net ⌊γ * ↑(2 * m)⌋₊ L
  else bitonicNetwork (2 * m)


/-! **Levels Needed** -/

/-- The least `L` with `2^(L+1) γ > 1`. -/
def sepLevels (γ : ℚ) : ℕ := Nat.clog 2 (⌊1 / (2 * γ)⌋₊ + 1)

theorem one_lt_pow_sepLevels {γ : ℚ} (hγ : 0 < γ) : 1 < 2 ^ (sepLevels γ + 1) * γ := by
  have h1 : ⌊1 / (2 * γ)⌋₊ + 1 ≤ 2 ^ sepLevels γ := Nat.le_pow_clog (by norm_num) _
  have h2 : 1 / (2 * γ) < (⌊1 / (2 * γ)⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one _
  have h3 : 1 / (2 * γ) < (2 : ℚ) ^ sepLevels γ := h2.trans_le (by exact_mod_cast h1)
  rw [div_lt_iff₀ (by positivity)] at h3
  rw [pow_succ]; linarith

/-- Past this many wire pairs, `L` levels reach the target boundary (`sepHalf_le_floor`). -/
def sepSmall (γ : ℚ) (L : ℕ) : ℕ := ⌈(2 : ℚ) ^ L / (2 ^ (L + 1) * γ - 1)⌉₊

/-- For `m ≥ sepSmall γ L` and `γ ≤ γₑ`, `⌈m / 2^L⌉ ≤ ⌊γₑ · 2 m⌋`. -/
theorem sepHalf_le_floor {γ γₑ : ℚ} {L m : ℕ} (hγ : γ ≤ γₑ) (hc : 1 < 2 ^ (L + 1) * γ)
    (hm : sepSmall γ L ≤ m) : sepHalf m L ≤ ⌊γₑ * ↑(2 * m)⌋₊ := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; have := sepHalf_le 0 L; omega
  have hk : 2 ^ L * sepHalf m L ≤ m + 2 ^ L := by
    have h := pow_mul_sepHalf_lt m L h0
    have e : 2 ^ L * sepHalf m L ≤ 2 ^ L * (sepHalf m L - 1) + 2 ^ L := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  set k := sepHalf m L
  have hkQ : (2 : ℚ) ^ L * k ≤ m + 2 ^ L := by exact_mod_cast hk
  have hc1 : (0 : ℚ) < 2 ^ (L + 1) * γ - 1 := by linarith
  have hmQ : (2 : ℚ) ^ L / (2 ^ (L + 1) * γ - 1) ≤ m := Nat.ceil_le.mp hm
  rw [div_le_iff₀ hc1] at hmQ
  apply Nat.le_floor
  have hp : (0 : ℚ) < 2 ^ L := by positivity
  have key : (2 : ℚ) ^ L * k ≤ 2 ^ L * (γ * (2 * m)) := by
    calc (2 : ℚ) ^ L * k ≤ m + 2 ^ L := hkQ
      _ ≤ m + m * (2 ^ (L + 1) * γ - 1) := by linarith
      _ = 2 ^ L * (γ * (2 * m)) := by ring
  have hk' : (k : ℚ) ≤ γ * (2 * m) := le_of_mul_le_mul_left key hp
  push_cast
  calc (k : ℚ) ≤ γ * (2 * m) := hk'
    _ ≤ γₑ * (2 * m) := mul_le_mul_of_nonneg_right hγ (by positivity)


/-! **Depth** -/

/-- Depth bound for `bitonicNetwork n`: `⌈log₂ n⌉ (⌈log₂ n⌉ + 1) / 2`. -/
def sortDepth (n : ℕ) : ℕ := Nat.clog 2 n * (Nat.clog 2 n + 1) / 2

theorem sortDepth_mono {a b : ℕ} (h : a ≤ b) : sortDepth a ≤ sortDepth b := by
  unfold sortDepth
  have := Nat.clog_mono_right 2 h
  exact Nat.div_le_div_right (Nat.mul_le_mul this (Nat.add_le_add_right this 1))

/-- Depth bound for `separatorNet γₑ ε L` with `γ ≤ γₑ`: `L + 1` halver depths, or the sorting
    network below `sepSmall γ L`. -/
def separatorDepth (γ ε : ℚ) (L : ℕ) (hε : 0 < ε) : ℕ :=
  max ((L + 1) * (sepHalvers ε L hε).depth) (sortDepth (2 * sepSmall γ L))

/-- Depth of flatMap ≤ sum of per-element depths. -/
lemma depth_flatMap_le_sum {n : ℕ} {ι : Type*} (l : List ι)
    (f : ι → List (Comparator n)) :
    (⟨l.flatMap f⟩ : ComparatorNetwork n).depth ≤
    (l.map (fun x ↦ (⟨f x⟩ : ComparatorNetwork n).depth)).sum := by
  induction l with
  | nil => simp [List.flatMap_nil, ComparatorNetwork.depth]
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    calc (⟨f x ++ xs.flatMap f⟩ : ComparatorNetwork n).depth
        ≤ (⟨f x⟩ : ComparatorNetwork n).depth +
          (⟨xs.flatMap f⟩ : ComparatorNetwork n).depth :=
          depth_append ⟨f x⟩ ⟨xs.flatMap f⟩
      _ ≤ _ + _ := Nat.add_le_add_left ih _

/-- A level costs one halver depth: its prefix and suffix are disjoint. -/
theorem sepLevel_depth_le {m d : ℕ} {net : (s : ℕ) → ComparatorNetwork (2 * s)}
    (hd : ∀ s, (net s).depth ≤ d) (T i : ℕ) : (sepLevel (m := m) net T i).depth ≤ d := by
  unfold sepLevel
  by_cases h : sepBound m T (i + 1) < sepBound m T i ∧ sepBound m T i ≤ m
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have h2 := sepBound_le_two_mul m T i
    refine depth_append_wire_disjoint _ _ d
      ((depth_shiftEmbed_le _ _ _ _).trans ((window_depth_le (by omega) _).trans (hd _)))
      ((depth_shiftEmbed_le _ _ _ _).trans ((window_depth_le (by omega) _).trans (hd _))) ?_
    intro c₁ h₁ c₂ h₂
    have r₁ := shiftEmbed_wires_range _ _ _ _ c₁ h₁
    have r₂ := shiftEmbed_wires_range _ _ _ _ c₂ h₂
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro e <;> have := congrArg Fin.val e <;> omega
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    simp [ComparatorNetwork.depth]

/-- The chain costs `L + 1` halver depths. -/
theorem sepChain_depth_le {m d : ℕ} {net : (s : ℕ) → ComparatorNetwork (2 * s)}
    (hd : ∀ s, (net s).depth ≤ d) (T L : ℕ) :
    (sepChain (m := m) net T L).depth ≤ (L + 1) * d := by
  unfold sepChain
  have hsum : ((List.range L).map fun i ↦
      (⟨(sepLevel (m := m) net T i).comparators⟩ : ComparatorNetwork (2 * m)).depth).sum ≤
      L * d := by
    have := List.sum_le_length_nsmul ((List.range L).map fun i ↦
      (⟨(sepLevel (m := m) net T i).comparators⟩ : ComparatorNetwork (2 * m)).depth) d (by
        intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
        exact sepLevel_depth_le hd T i)
    simpa using this
  calc (⟨(net m).comparators ++ _⟩ : ComparatorNetwork (2 * m)).depth
      ≤ (net m).depth + (⟨(List.range L).flatMap fun i ↦
          (sepLevel (m := m) net T i).comparators⟩ : ComparatorNetwork (2 * m)).depth :=
        depth_append _ _
    _ ≤ d + L * d := Nat.add_le_add (hd m) ((depth_flatMap_le_sum _ _).trans hsum)
    _ = (L + 1) * d := by ring

/-- Depth bound for `separatorNet`, for every `γₑ ≥ γ` when `2^(L+1) γ > 1`. -/
theorem separatorNet_depth_le {γ γₑ ε : ℚ} {L : ℕ} (hε : 0 < ε) (hγ : γ ≤ γₑ)
    (hc : 1 < 2 ^ (L + 1) * γ) (m : ℕ) :
    (separatorNet γₑ ε L hε m).depth ≤ separatorDepth γ ε L hε := by
  unfold separatorNet separatorDepth
  by_cases h : sepHalf m L ≤ ⌊γₑ * ↑(2 * m)⌋₊
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact (sepChain_depth_le (sepHalvers ε L hε).depth_le _ L).trans (le_max_left _ _)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hm : m < sepSmall γ L := by
      by_contra h'; exact h (sepHalf_le_floor hγ hc (not_lt.mp h'))
    exact (bitonicNetwork_depth_le_triangle _).trans
      ((sortDepth_mono (by omega : 2 * m ≤ 2 * sepSmall γ L)).trans (le_max_right _ _))


/-! **Trivial Cases** -/

/-- When `⌊γn⌋₊ = 0`, `SepInitial` holds trivially: the filter set is empty
    because `⌊γ'n⌋₊ = 0` for all `γ' ≤ γ`. -/
lemma sepInitial_trivial {n : ℕ} (w : Fin n → Fin n) (γ ε : ℝ)
    (hε : 0 ≤ ε) (_hγ : 0 ≤ γ) (hfloor : ⌊γ * ↑n⌋₊ = 0) :
    SepInitial w γ ε := by
  intro γ' hγ' hγ'_le
  have hfloor' : ⌊γ' * ↑n⌋₊ = 0 := by
    apply Nat.eq_zero_of_le_zero
    calc ⌊γ' * ↑n⌋₊ ≤ ⌊γ * ↑n⌋₊ :=
          Nat.floor_le_floor (mul_le_mul_of_nonneg_right hγ'_le (Nat.cast_nonneg _))
      _ = 0 := hfloor
  have hempty : (Finset.univ.filter (fun pos : Fin n ↦
      ⌊γ * ↑(Fintype.card (Fin n))⌋₊ ≤ rank pos ∧
        rank (w pos) < ⌊γ' * ↑(Fintype.card (Fin n))⌋₊)).card = 0 := by
    rw [show Fintype.card (Fin n) = n from Fintype.card_fin n, hfloor']
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _ ⟨_, h⟩; omega
  show (↑(Finset.univ.filter _).card : ℝ) ≤ _
  rw [hempty]; push_cast
  exact mul_nonneg (mul_nonneg hε hγ') (Nat.cast_nonneg _)

/-- When `⌊γn⌋₊ = 0`, `SepFinal` holds trivially (dual). -/
lemma sepFinal_trivial {n : ℕ} (w : Fin n → Fin n) (γ ε : ℝ)
    (hε : 0 ≤ ε) (_hγ : 0 ≤ γ) (hfloor : ⌊γ * ↑n⌋₊ = 0) :
    SepFinal w γ ε := by
  show SepInitial (α := (Fin n)ᵒᵈ) w γ ε
  intro γ' hγ' hγ'_le
  have hfloor' : ⌊γ' * ↑n⌋₊ = 0 := by
    apply Nat.eq_zero_of_le_zero
    calc ⌊γ' * ↑n⌋₊ ≤ ⌊γ * ↑n⌋₊ :=
          Nat.floor_le_floor (mul_le_mul_of_nonneg_right hγ'_le (Nat.cast_nonneg _))
      _ = 0 := hfloor
  have hempty : (Finset.univ.filter (fun pos : (Fin n)ᵒᵈ ↦
      ⌊γ * ↑(Fintype.card (Fin n)ᵒᵈ)⌋₊ ≤ @rank _ (OrderDual.fintype _)
        (OrderDual.instLinearOrder _) pos ∧
        @rank _ (OrderDual.fintype _) (OrderDual.instLinearOrder _) (w pos) <
          ⌊γ' * ↑(Fintype.card (Fin n)ᵒᵈ)⌋₊)).card = 0 := by
    simp only [Fintype.card_orderDual, Fintype.card_fin, hfloor']
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _ ⟨_, h⟩; omega
  calc (↑(Finset.univ.filter _).card : ℝ) = ↑(0 : ℕ) := by exact_mod_cast hempty
    _ ≤ ε * γ' * ↑(Fintype.card (Fin n)ᵒᵈ) := by
        push_cast; exact mul_nonneg (mul_nonneg hε hγ') (Nat.cast_nonneg _)


end
