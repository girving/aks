module
/-
  # The Padded Block Separator

  The block separator on `R * N` wires, cut down to `n` real wires between `lo` wires of `⊥`
  padding at the start and `lo` of `⊤` padding at the end: `AKS/Halver/BlockPadHalver.lean` with
  the mixing bound with damped rounding (`block_excess_pad_damped`). Round `t` labels row `r` by
  `r % D t` and takes it from the neighbor of that label in `G t`; `D t` need not divide `R`.

  Key results:
  - `labelRev`, `rev_label`: reversing the rows permutes the labels
  - `blockNet_zeros_pad_le_gen`, `blockNet_ones_pad_le_gen`: few real zeros (ones) beyond a
    threshold row
  - `padNet_isSeparator`
-/

public import AKS.Halver.BlockPadHalver
public import AKS.Separator.BlockDamped
public import AKS.Separator.BlockSep

@[expose] public section

open Finset BigOperators

variable {N R : ℕ} {D : ℕ → ℕ} {sorter : ComparatorNetwork R} {merger : ℕ → ComparatorNetwork R}

/-- Reversing the rows of `R` maps label `i` to `(R - 1 - i) mod D`. -/
def labelRev (R : ℕ) {D : ℕ} (hD : 0 < D) : Equiv.Perm (Fin D) :=
  Function.Involutive.toPerm (fun i ↦ ⟨((R - 1) % D + D - i.val) % D, Nat.mod_lt _ hD⟩)
    fun i ↦ by
      apply Fin.ext
      have hc := Nat.mod_lt (R - 1) hD
      have hi := i.isLt
      set c := (R - 1) % D
      show (c + D - (c + D - i.val) % D) % D = i.val
      rcases le_or_gt i.val c with h | h
      · have e1 : (c + D - i.val) % D = c - i.val := by
          rw [show c + D - i.val = c - i.val + D by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [e1, show c + D - (c - i.val) = i.val + D by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hi]
      · have e1 : (c + D - i.val) % D = c + D - i.val := Nat.mod_eq_of_lt (by omega)
        rw [e1, show c + D - (c + D - i.val) = i.val by omega, Nat.mod_eq_of_lt hi]

theorem rev_label {D : ℕ} (hD : 0 < D) (r : Fin R) (h : (Fin.rev r).val % D < D) :
    (⟨(Fin.rev r).val % D, h⟩ : Fin D) = labelRev R hD ⟨r.val % D, Nat.mod_lt _ hD⟩ := by
  apply Fin.ext
  show (Fin.rev r).val % D = ((R - 1) % D + D - r.val % D) % D
  rw [Fin.val_rev]
  have hr := r.isLt
  have h1 : r.val % D ≤ (R - 1) % D + D := (Nat.mod_lt _ hD).le.trans (Nat.le_add_left _ _)
  zify [show r.val ≤ R - 1 by omega, show 1 ≤ R by omega, h1,
    show r.val + 1 ≤ R from hr]
  have e : ((R : ℤ) - 1) % D + D - r.val % D = (((R : ℤ) - 1) % D - r.val % D) + D := by ring
  rw [e, Int.add_emod_right, ← Int.sub_emod]
  congr 1
  ring

/-- Few real zeros end in the bottom half. The padding is the first `lo` wires, which are zeros. -/
theorem blockNet_zeros_pad_le_gen (G : (t : ℕ) → RegularGraph N (D t)) (hD : ∀ t, 0 < D t)
    (hR : 0 < R) (P : ℕ → Fin R → Equiv.Perm (Fin N))
    (hP : ∀ t r v, P t r v = (G t).neighbor v ⟨r.val % D t, Nat.mod_lt _ (hD t)⟩)
    (hs : ∀ v : Fin R → Bool, Monotone (sorter.exec v)) (hm : ∀ t, MergesRows (merger t) (P t))
    {β : ℕ → ℝ} {ε c γ p₀ κ B Q Δ δL : ℝ} (hβ : ∀ t, spectralGap (G t) ≤ β t) (hε : 0 < ε)
    (T lo : ℕ) (hT : 1 ≤ T) (hA : lo / N + 1 ≤ R) (hlo : lo ≤ R * N)
    (hB : (∏ t ∈ range T, β t) ^ 2 ≤ B)
    (hΔ : ∑ t ∈ range T, ((D t : ℝ) + 1) / (2 * R) ≤ Δ)
    (hδL : ((D (T - 1) : ℝ) + 1) / (2 * R) ≤ δL)
    (hQ : ∑ k ∈ range (T - 1), ((D k : ℝ) + 1) / (2 * R) * ∏ s ∈ Ico (k + 1) T, β s ≤ Q)
    (H : DampedCond ε c γ p₀ κ B Q Δ δL) {h : ℕ}
    (hh : c * R + ((lo / N : ℕ) + 1) ≤ h)
    (v : Fin (R * N) → Bool) (hv : ∀ x : Fin (R * N), x.val < lo → v x = false) {K : ℕ}
    (hKz : countZeros v = lo + K) (hK : (K : ℝ) ≤ γ * (R * N)) :
    (#{x | N * h ≤ x.val ∧ (blockNet sorter merger P T).exec v x = false} : ℝ) ≤
      ε * K := by
  set z := zeros sorter merger P v with hz
  set a : ℕ → Fin N → ℕ := fun t w ↦ padRows P lo t w (hA := hA) with ha
  have pv : Padded lo (R * N - lo) v := ⟨hv, fun x hx ↦ by have := x.isLt; omega⟩
  have total : ∀ t, ∑ w : Fin N, z t w = countZeros v := fun t ↦ by
    rw [← countZeros_exec (blockNet sorter merger P t) v, countZeros,
      card_wire (route P t)]
    rfl
  have zle : ∀ t w, z t w ≤ R := fun t w ↦ countZeros_le _
  have haz : ∀ t w, a t w ≤ z t w := fun t w ↦ by
    simp only [ha]
    rw [← padRows_eq_card P lo t w hA, hz]
    unfold zeros countZeros blockOut
    refine card_le_card fun r hr ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact (pv.exec (blockNet sorter merger P t)).1 _ hr
  have sa : ∀ t, ∑ w, a t w = lo := fun t ↦ sum_padRows _ lo t hA hlo
  have sza : ∑ w, (z 0 w - a 0 w) = K := by
    rw [sum_tsub_distrib _ fun w _ ↦ haz 0 w, total, sa, hKz, Nat.add_sub_cancel_left]
  have ex := block_excess_pad_damped G hD hR hβ hε T (lo / N) hT hA hB hΔ hδL hQ H
    (fun _ ↦ Equiv.refl _) z a zle (haz 0) (fun w ↦ padRows_bounds _ lo 0 w _)
    (fun t w ↦ by
      rw [hz, zeros_succ hs hm]
      simp only [hP]
      rfl)
    (fun t w ↦ by
      simp only [ha]
      rw [padRows_succ _ lo t w hA]
      simp only [hP]
      rfl)
    (fun t ↦ (total t).trans (total 0).symm) (fun t ↦ (sa t).trans (sa 0).symm)
    (by
      have : (∑ w : Fin N, ((z 0 w : ℝ) - a 0 w)) = K := by
        rw [← sza, Nat.cast_sum]
        exact sum_congr rfl fun w _ ↦ (Nat.cast_sub (haz 0 w)).symm
      rw [this]; exact hK)
  have cast : (∑ w : Fin N, ((z 0 w : ℝ) - a 0 w)) = K := by
    rw [← sza, Nat.cast_sum]
    exact sum_congr rfl fun w _ ↦ (Nat.cast_sub (haz 0 w)).symm
  rw [cast] at ex
  refine le_trans ?_ ex
  rw [card_wire (route P T)]
  push_cast
  refine sum_le_sum fun w _ ↦ ?_
  have c : #{r : Fin R | N * h ≤ (wire r (route P T r w)).val ∧
      (blockNet sorter merger P T).exec v (wire r (route P T r w)) =
        false} = z T w - h := by
    have e : ∀ r : Fin R, (N * h ≤ (wire r (route P T r w)).val ∧
        (blockNet sorter merger P T).exec v (wire r (route P T r w)) =
          false) ↔ (h ≤ r.val ∧ r.val < z T w) := fun r ↦ by
      rw [le_wire]
      exact and_congr_right fun _ ↦ (blockOut_monotone hs hm v T w).eq_false_iff_lt r
    simp only [e]
    rw [← card_map Fin.valEmbedding, ← Nat.card_Ico]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hx
      exact ⟨⟨x, hx.2.trans_le (zle T w)⟩, hx, rfl⟩
  rw [c]
  rcases le_total h (z T w) with a | a
  · rw [Nat.cast_sub a]
    exact le_max_of_le_left (by linarith)
  · rw [Nat.sub_eq_zero_of_le a, Nat.cast_zero]
    exact le_max_right _ _

/-- Few real ones end in the top rows. The padding is the last `lo` wires, which are ones. -/
theorem blockNet_ones_pad_le_gen (G : (t : ℕ) → RegularGraph N (D t)) (hD : ∀ t, 0 < D t)
    (hR : 0 < R) (P : ℕ → Fin R → Equiv.Perm (Fin N))
    (hP : ∀ t r v, P t r v = (G t).neighbor v ⟨r.val % D t, Nat.mod_lt _ (hD t)⟩)
    (hs : ∀ v : Fin R → Bool, Monotone (sorter.exec v)) (hm : ∀ t, MergesRows (merger t) (P t))
    {β : ℕ → ℝ} {ε c γ p₀ κ B Q Δ δL : ℝ} (hβ : ∀ t, spectralGap (G t) ≤ β t) (hε : 0 < ε)
    (T lo : ℕ) (hT : 1 ≤ T) (hA : lo / N + 1 ≤ R) (hlo : lo ≤ R * N)
    (hB : (∏ t ∈ range T, β t) ^ 2 ≤ B)
    (hΔ : ∑ t ∈ range T, ((D t : ℝ) + 1) / (2 * R) ≤ Δ)
    (hδL : ((D (T - 1) : ℝ) + 1) / (2 * R) ≤ δL)
    (hQ : ∑ k ∈ range (T - 1), ((D k : ℝ) + 1) / (2 * R) * ∏ s ∈ Ico (k + 1) T, β s ≤ Q)
    (H : DampedCond ε c γ p₀ κ B Q Δ δL) {h : ℕ}
    (hh : (h : ℝ) + (c * R + ((lo / N : ℕ) + 1)) ≤ R) (hhR : h ≤ R)
    (v : Fin (R * N) → Bool) (hv : ∀ x : Fin (R * N), R * N - lo ≤ x.val → v x = true)
    {K : ℕ} (hKo : countOnes v = lo + K) (hK : (K : ℝ) ≤ γ * (R * N)) :
    (#{x | x.val < N * h ∧ (blockNet sorter merger P T).exec v x = true} : ℝ) ≤
      ε * K := by
  set z := zeros sorter merger P v with hz
  set b : ℕ → Fin N → ℕ := fun t w ↦ padRowsEnd P lo t w (hA := hA) with hb
  have pv : Padded 0 (R * N - lo) v := ⟨fun x hx ↦ absurd hx (Nat.not_lt_zero _),
    fun x hx ↦ hv x (by omega)⟩
  have zle : ∀ t w, z t w ≤ R := fun t w ↦ countZeros_le _
  have out : ∀ t (r : Fin R) w,
      (blockNet sorter merger P t).exec v (wire r (route P t r w)) =
        true ↔ z t w ≤ r.val := fun t r w ↦ by
    rw [← not_lt, ← Bool.not_eq_false]
    exact not_congr ((blockOut_monotone hs hm v t w).eq_false_iff_lt r)
  have ones : ∀ t w, #{r : Fin R | z t w ≤ r.val} = R - z t w := fun t w ↦ by
    have e := card_ge_sub (R := R) (R - z t w) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self (zle t w)] at e
  have total : ∀ t, ∑ w : Fin N, (R - z t w) = countOnes v := fun t ↦ by
    rw [← network_preserves_countOnes (blockNet sorter merger P t) v, countOnes,
      card_wire (route P t)]
    refine sum_congr rfl fun w _ ↦ ?_
    simp only [out]
    exact (ones t w).symm
  have hbo : ∀ t w, b t w ≤ R - z t w := fun t w ↦ by
    simp only [hb]
    rw [← padRowsEnd_eq_card P lo t w hA hlo, ← ones t w]
    refine card_le_card fun r hr ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [← out]
    exact (pv.exec (blockNet sorter merger P t)).2 _ (by omega)
  have sb : ∀ t, ∑ w, b t w = lo := fun t ↦ sum_padRowsEnd _ lo t hA hlo
  have sob : ∑ w, (R - z 0 w - b 0 w) = K := by
    rw [sum_tsub_distrib _ fun w _ ↦ hbo 0 w, total, sb, hKo, Nat.add_sub_cancel_left]
  have ex := block_excess_pad_damped G hD hR hβ hε T (lo / N) hT hA hB hΔ hδL hQ H
    (fun t ↦ labelRev R (hD t)) (fun t w ↦ R - z t w) b (fun t w ↦ Nat.sub_le _ _) (hbo 0)
    (fun w ↦ padRowsEnd_bounds _ lo 0 w _)
    (fun t w ↦ by
      have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin R)))
        fun r ↦ r.val < z t (P t r w)
      rw [card_univ, Fintype.card_fin] at c
      rw [hz, zeros_succ hs hm, ← hz]
      refine (Nat.sub_eq_of_eq_add' c.symm).trans ?_
      have e : ∀ r : Fin R, (¬r.val < z t (P t r w)) ↔
          R - (R - z t (P t r w)) ≤ r.val := fun r ↦ by
        rw [Nat.sub_sub_self (zle _ _), not_lt]
      simp only [e]
      rw [card_rev (fun r ↦ R - z t (P t r w)) fun r ↦ Nat.sub_le _ _]
      simp only [hP, rev_label (hD t)])
    (fun t w ↦ by
      simp only [hb]
      rw [padRowsEnd_succ _ lo t w hA hlo,
        card_rev (fun r ↦ padRowsEnd P lo t (P t r w) (hA := hA))
          fun r ↦ (padRowsEnd_bounds _ lo t _ _).2.trans hA]
      simp only [hP, rev_label (hD t)])
    (fun t ↦ (total t).trans (total 0).symm) (fun t ↦ (sb t).trans (sb 0).symm)
    (by
      have : (∑ w : Fin N, (((R - z 0 w : ℕ) : ℝ) - b 0 w)) = K := by
        rw [← sob, Nat.cast_sum]
        exact sum_congr rfl fun w _ ↦ (Nat.cast_sub (hbo 0 w)).symm
      rw [this]; exact hK)
  have cast : (∑ w : Fin N, (((R - z 0 w : ℕ) : ℝ) - b 0 w)) = K := by
    rw [← sob, Nat.cast_sum]
    exact sum_congr rfl fun w _ ↦ (Nat.cast_sub (hbo 0 w)).symm
  rw [cast] at ex
  refine le_trans ?_ ex
  rw [card_wire (route P T), Nat.cast_sum]
  refine sum_le_sum fun w _ ↦ ?_
  have c : #{r : Fin R | (wire r (route P T r w)).val < N * h ∧
      (blockNet sorter merger P T).exec v (wire r (route P T r w)) =
        true} = h - z T w := by
    simp only [out, ← not_le, le_wire]
    rw [← card_map Fin.valEmbedding, ← Nat.card_Ico]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr.2, not_le.mp hr.1⟩
    · intro hx
      exact ⟨⟨x, by have := hx.2; omega⟩, ⟨not_le.mpr hx.2, hx.1⟩, rfl⟩
  rw [c, Nat.cast_sub (zle T w)]
  rcases le_total (z T w) h with a | a
  · rw [Nat.cast_sub a]
    exact le_max_of_le_left (by linarith)
  · rw [Nat.sub_eq_zero_of_le a, Nat.cast_zero]
    exact le_max_right _ _

/-- The block network with `lo` wires of padding at each end is a `(γ, ε)`-separator on the `n`
    wires between them. The mixing runs at the block threshold `γb ≥ γ n / (D J N)`, and the
    threshold row `h` covers the first `lo + ⌊γ n⌋` wires. -/
theorem padNet_isSeparator (G : (t : ℕ) → RegularGraph N (D t)) (hD : ∀ t, 0 < D t)
    (hR : 0 < R) (P : ℕ → Fin R → Equiv.Perm (Fin N))
    (hP : ∀ t r v, P t r v = (G t).neighbor v ⟨r.val % D t, Nat.mod_lt _ (hD t)⟩)
    (hs : ∀ v : Fin R → Bool, Monotone (sorter.exec v)) (hm : ∀ t, MergesRows (merger t) (P t))
    {β : ℕ → ℝ} {ε c γ γb p₀ κ B Q Δ δL : ℝ} (hβ : ∀ t, spectralGap (G t) ≤ β t) (hε : 0 < ε)
    (T lo : ℕ) (hT : 1 ≤ T) (hA : lo / N + 1 ≤ R)
    (hB : (∏ t ∈ range T, β t) ^ 2 ≤ B)
    (hΔ : ∑ t ∈ range T, ((D t : ℝ) + 1) / (2 * R) ≤ Δ)
    (hδL : ((D (T - 1) : ℝ) + 1) / (2 * R) ≤ δL)
    (hQ : ∑ k ∈ range (T - 1), ((D k : ℝ) + 1) / (2 * R) * ∏ s ∈ Ico (k + 1) T, β s ≤ Q)
    (H : DampedCond ε c γb p₀ κ B Q Δ δL)
    {n : ℕ} (hn : lo + n + lo = R * N) (hγb : γ * n ≤ γb * (R * N))
    {h : ℕ} (hh : c * R + ((lo / N : ℕ) + 1) ≤ h) (hhR : h ≤ R)
    (hhn : N * h ≤ lo + ⌊γ * n⌋₊) :
    IsSeparator ((blockNet sorter merger P T).window lo n) γ ε := by
  intro v
  set B := blockNet sorter merger P T
  have hle : lo + n ≤ R * N := by omega
  have hlo : lo ≤ R * N := by omega
  have wv : ∀ i : Fin n, (windowWire lo hle i).val = lo + i.val := fun _ ↦ rfl
  have hK : ∀ γ' : ℝ, 0 ≤ γ' → γ' ≤ γ → (⌊γ' * (n : ℝ)⌋₊ : ℝ) ≤ γb * (R * N) :=
    fun γ' h0 h1 ↦ by
      calc (⌊γ' * (n : ℝ)⌋₊ : ℝ) ≤ γ' * n := Nat.floor_le (mul_nonneg h0 (Nat.cast_nonneg _))
        _ ≤ γ * n := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ ≤ _ := hγb
  have hεk : ∀ γ' : ℝ, 0 ≤ γ' → ε * (⌊γ' * (n : ℝ)⌋₊ : ℝ) ≤ ε * γ' * n := fun γ' h0 ↦ by
    rw [mul_assoc ε]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg h0 (Nat.cast_nonneg _))) hε.le
  have hkn : ∀ γ' : ℝ, 0 ≤ γ' → γ' ≤ γ → γ ≤ 1 → ⌊γ' * (n : ℝ)⌋₊ ≤ n := fun γ' h0 h1 h2 ↦ by
    refine Nat.floor_le_of_le ?_
    calc γ' * (n : ℝ) ≤ 1 * n :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Nat.cast_nonneg _)
      _ = n := one_mul _
  by_cases hγ1 : γ ≤ 1
  swap
  · -- `γ > 1`: `⌊γ n⌋ ≥ n`, so the conditions on positions are empty
    have big : n ≤ ⌊γ * (n : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      calc (n : ℝ) = 1 * n := (one_mul _).symm
        _ ≤ γ * n := mul_le_mul_of_nonneg_right (le_of_lt (not_le.mp hγ1)) (Nat.cast_nonneg _)
    constructor
    · intro γ' hγ' _
      simp only [Fintype.card_fin, rank_fin_val]
      have : (univ.filter fun i : Fin n ↦ ⌊γ * (n : ℝ)⌋₊ ≤ i.val ∧
          (((B.window lo n).exec v) i).val < ⌊γ' * (n : ℝ)⌋₊) = ∅ := by
        ext i; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := i.isLt; omega
      rw [this, card_empty, Nat.cast_zero]
      positivity
    · refine sepFinal_of_val fun γ' hγ' _ ↦ ?_
      have : (univ.filter fun i : Fin n ↦ i.val + ⌊γ * (n : ℝ)⌋₊ < n ∧
          n - ⌊γ' * (n : ℝ)⌋₊ ≤ (((B.window lo n).exec v) i).val) = ∅ := by
        ext i; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [this, card_empty, Nat.cast_zero]
      positivity
  constructor
  · intro γ' hγ' hγ'γ
    simp only [Fintype.card_fin, rank_fin_val]
    set k := ⌊γ' * (n : ℝ)⌋₊
    have hk : k ≤ n := hkn γ' hγ' hγ'γ hγ1
    let g : Fin n → Bool := fun x ↦ decide (k ≤ x.val)
    have hg : Monotone g := fun a b ab ↦ by
      simp only [g, Bool.le_iff_imp, decide_eq_true_eq]
      exact fun h ↦ h.trans ab
    have zk : countZeros (g ∘ v) = k := by
      simp only [countZeros, Function.comp, g, decide_eq_false_iff_not, not_le]
      rw [card_perm_val v (· < k)]
      refine Eq.trans ?_ (card_range k)
      congr 1
      ext x
      simp only [mem_filter, mem_range]
      omega
    set V : Fin (R * N) → Bool := padBool lo n (g ∘ v)
    have b := blockNet_zeros_pad_le_gen G hD hR P hP hs hm hβ hε T lo hT hA hlo hB hΔ hδL hQ H
      hh V (padBool_padded lo _).1 (K := k) (by rw [countZeros_padBool hle, zk])
      (hK γ' hγ' hγ'γ)
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (windowWire lo hle) ?_
      fun a _ b _ e ↦ windowWire_inj.mp e)) (b.trans (hεk γ' hγ'))
    intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    refine ⟨by rw [wv]; omega, ?_⟩
    rw [window_exec hle B V (g ∘ v) (padBool_padded lo _) (padBool_window hle _),
      ← ComparatorNetwork.exec_comp_monotone _ hg]
    simp only [Function.comp, g, decide_eq_false_iff_not, not_le]
    exact hi.2
  · refine sepFinal_of_val fun γ' hγ' hγ'γ ↦ ?_
    set k := ⌊γ' * (n : ℝ)⌋₊
    have hk : k ≤ n := hkn γ' hγ' hγ'γ hγ1
    let g : Fin n → Bool := fun x ↦ decide (n - k ≤ x.val)
    have hg : Monotone g := fun a b ab ↦ by
      simp only [g, Bool.le_iff_imp, decide_eq_true_eq]
      exact fun h ↦ h.trans ab
    have ok : countOnes (g ∘ v) = k := by
      simp only [countOnes, Function.comp, g, decide_eq_true_eq]
      rw [card_perm_val v (n - k ≤ ·)]
      have : {x ∈ range n | n - k ≤ x} = Ico (n - k) n := by
        ext x
        simp only [mem_filter, mem_range, mem_Ico]
        omega
      rw [this, Nat.card_Ico]
      omega
    set V : Fin (R * N) → Bool := padBool lo n (g ∘ v)
    have hh' : ((R - h : ℕ) : ℝ) + (c * R + ((lo / N : ℕ) + 1)) ≤ R := by
      rw [Nat.cast_sub hhR]; linarith
    have b := blockNet_ones_pad_le_gen G hD hR P hP hs hm hβ hε T lo hT hA hlo hB hΔ hδL hQ H
      hh' (Nat.sub_le _ _) V (fun x hx ↦ (padBool_padded lo _).2 x (by omega)) (K := k)
      (by rw [countOnes_padBool hle, ok]; omega) (hK γ' hγ' hγ'γ)
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (windowWire lo hle) ?_
      fun a _ b _ e ↦ windowWire_inj.mp e)) (b.trans (hεk γ' hγ'))
    intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    have e : N * (R - h) = R * N - N * h := by rw [Nat.mul_sub]; ring_nf
    refine ⟨by rw [wv, e]; omega, ?_⟩
    rw [window_exec hle B V (g ∘ v) (padBool_padded lo _) (padBool_window hle _),
      ← ComparatorNetwork.exec_comp_monotone _ hg]
    simp only [Function.comp, g, decide_eq_true_eq]
    exact hi.2

end
