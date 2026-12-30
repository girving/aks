module
/-
  # The Padded Block Separator

  The block separator on `D * J * N` wires, cut down to `n` real wires between `lo` wires of `⊥`
  padding at the start and `lo` of `⊤` padding at the end: `AKS/Halver/BlockPadHalver.lean` with
  the mixing bound taken at threshold `γ` (`block_excess_pad_le_gen`).

  Key results:
  - `blockNet_zeros_pad_le_gen`, `blockNet_ones_pad_le_gen`: few real zeros (ones) beyond a
    threshold row
  - `padNet_isSeparator`
-/

public import AKS.Halver.BlockPadHalver
public import AKS.Separator.BlockPadMixing
public import AKS.Separator.BlockSep

@[expose] public section

open Finset BigOperators

variable {N D J : ℕ} {sorter merger : ComparatorNetwork (D * J)}

/-- Few real zeros end in the bottom half. The padding is the first `lo` wires, which are zeros. -/
theorem blockNet_zeros_pad_le_gen (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε γ σ : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hγ0 : 0 < γ) (hγ2 : γ ≤ 1 / 2) (hσ : 0 ≤ σ) (T lo : ℕ)
    (hA : lo / N + 1 ≤ D * J) (hlo : lo ≤ D * J * N)
    (hT : (1 - γ) * β ^ (2 * T) + 2 * ε * T * (D + 1) / (D * J) +
      4 * ε * ((lo / N : ℕ) + 1) / (D * J) + 4 * ε * σ ≤ 4 * ε ^ 2 * γ) {h : ℕ} (hh : (γ - σ) * (D * J) ≤ h)
    (v : Fin (D * J * N) → Bool) (hv : ∀ x : Fin (D * J * N), x.val < lo → v x = false) {K : ℕ}
    (hKz : countZeros v = lo + K) (hK : (K : ℝ) ≤ γ * (D * J * N)) :
    (#{x | N * h ≤ x.val ∧ (blockNet sorter merger (rowPerm hD P) T).exec v x = false} : ℝ) ≤
      ε * K := by
  set z := zeros sorter merger (rowPerm hD P) v with hz
  set a : ℕ → Fin N → ℕ := fun t w ↦ padRows (rowPerm hD P) lo t w (hA := hA) with ha
  have pv : Padded lo (D * J * N - lo) v := ⟨hv, fun x hx ↦ by have := x.isLt; omega⟩
  have total : ∀ t, ∑ w : Fin N, z t w = countZeros v := fun t ↦ by
    rw [← countZeros_exec (blockNet sorter merger (rowPerm hD P) t) v, countZeros,
      card_wire (route (rowPerm hD P) t)]
    rfl
  have zle : ∀ t w, z t w ≤ D * J := fun t w ↦ countZeros_le _
  have haz : ∀ t w, a t w ≤ z t w := fun t w ↦ by
    simp only [ha]
    rw [← padRows_eq_card (rowPerm hD P) lo t w hA, hz]
    unfold zeros countZeros blockOut
    refine card_le_card fun r hr ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact (pv.exec (blockNet sorter merger (rowPerm hD P) t)).1 _ hr
  have sa : ∀ t, ∑ w, a t w = lo := fun t ↦ sum_padRows _ lo t hA hlo
  have sza : ∑ w, (z 0 w - a 0 w) = K := by
    rw [sum_tsub_distrib _ fun w _ ↦ haz 0 w, total, sa, hKz, Nat.add_sub_cancel_left]
  have ex := block_excess_pad_le_gen G hD hJ hβ hε hε2 hγ0 hγ2 hσ T (lo / N) hA (by exact_mod_cast hT)
    (Equiv.refl _) z a (zle 0) (haz 0) (fun w ↦ padRows_bounds _ lo 0 w _)
    (fun t w ↦ by
      rw [hz, zeros_succ hs hm]
      simp only [rowPerm, hP]
      rfl)
    (fun t w ↦ by
      simp only [ha]
      rw [padRows_succ _ lo t w hA]
      simp only [rowPerm, hP]
      rfl)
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
  rw [card_wire (route (rowPerm hD P) T)]
  push_cast
  refine sum_le_sum fun w _ ↦ ?_
  have c : #{r : Fin (D * J) | N * h ≤ (wire r (route (rowPerm hD P) T r w)).val ∧
      (blockNet sorter merger (rowPerm hD P) T).exec v (wire r (route (rowPerm hD P) T r w)) =
        false} = z T w - h := by
    have e : ∀ r : Fin (D * J), (N * h ≤ (wire r (route (rowPerm hD P) T r w)).val ∧
        (blockNet sorter merger (rowPerm hD P) T).exec v (wire r (route (rowPerm hD P) T r w)) =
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
theorem blockNet_ones_pad_le_gen (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε γ σ : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hγ0 : 0 < γ) (hγ2 : γ ≤ 1 / 2) (hσ : 0 ≤ σ) (T lo : ℕ)
    (hA : lo / N + 1 ≤ D * J) (hlo : lo ≤ D * J * N)
    (hT : (1 - γ) * β ^ (2 * T) + 2 * ε * T * (D + 1) / (D * J) +
      4 * ε * ((lo / N : ℕ) + 1) / (D * J) + 4 * ε * σ ≤ 4 * ε ^ 2 * γ) {h : ℕ} (hh : (h : ℝ) ≤ (1 - (γ - σ)) * (D * J)) (hhR : h ≤ D * J)
    (v : Fin (D * J * N) → Bool) (hv : ∀ x : Fin (D * J * N), D * J * N - lo ≤ x.val → v x = true)
    {K : ℕ} (hKo : countOnes v = lo + K) (hK : (K : ℝ) ≤ γ * (D * J * N)) :
    (#{x | x.val < N * h ∧ (blockNet sorter merger (rowPerm hD P) T).exec v x = true} : ℝ) ≤
      ε * K := by
  set z := zeros sorter merger (rowPerm hD P) v with hz
  set b : ℕ → Fin N → ℕ := fun t w ↦ padRowsEnd (rowPerm hD P) lo t w (hA := hA) with hb
  have pv : Padded 0 (D * J * N - lo) v := ⟨fun x hx ↦ absurd hx (Nat.not_lt_zero _),
    fun x hx ↦ hv x (by omega)⟩
  have zle : ∀ t w, z t w ≤ D * J := fun t w ↦ countZeros_le _
  have out : ∀ t (r : Fin (D * J)) w,
      (blockNet sorter merger (rowPerm hD P) t).exec v (wire r (route (rowPerm hD P) t r w)) =
        true ↔ z t w ≤ r.val := fun t r w ↦ by
    rw [← not_lt, ← Bool.not_eq_false]
    exact not_congr ((blockOut_monotone hs hm v t w).eq_false_iff_lt r)
  have ones : ∀ t w, #{r : Fin (D * J) | z t w ≤ r.val} = D * J - z t w := fun t w ↦ by
    have e := card_ge_sub (R := D * J) (D * J - z t w) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self (zle t w)] at e
  have total : ∀ t, ∑ w : Fin N, (D * J - z t w) = countOnes v := fun t ↦ by
    rw [← network_preserves_countOnes (blockNet sorter merger (rowPerm hD P) t) v, countOnes,
      card_wire (route (rowPerm hD P) t)]
    refine sum_congr rfl fun w _ ↦ ?_
    simp only [out]
    exact (ones t w).symm
  have hbo : ∀ t w, b t w ≤ D * J - z t w := fun t w ↦ by
    simp only [hb]
    rw [← padRowsEnd_eq_card (rowPerm hD P) lo t w hA hlo, ← ones t w]
    refine card_le_card fun r hr ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [← out]
    exact (pv.exec (blockNet sorter merger (rowPerm hD P) t)).2 _ (by omega)
  have sb : ∀ t, ∑ w, b t w = lo := fun t ↦ sum_padRowsEnd _ lo t hA hlo
  have sob : ∑ w, (D * J - z 0 w - b 0 w) = K := by
    rw [sum_tsub_distrib _ fun w _ ↦ hbo 0 w, total, sb, hKo, Nat.add_sub_cancel_left]
  have ex := block_excess_pad_le_gen G hD hJ hβ hε hε2 hγ0 hγ2 hσ T (lo / N) hA (by exact_mod_cast hT)
    Fin.revPerm (fun t w ↦ D * J - z t w) b (fun w ↦ Nat.sub_le _ _) (hbo 0)
    (fun w ↦ padRowsEnd_bounds _ lo 0 w _)
    (fun t w ↦ by
      have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin (D * J))))
        fun r ↦ r.val < z t (rowPerm hD P r w)
      rw [card_univ, Fintype.card_fin] at c
      rw [hz, zeros_succ hs hm, ← hz]
      refine (Nat.sub_eq_of_eq_add' c.symm).trans ?_
      have e : ∀ r : Fin (D * J), (¬r.val < z t (rowPerm hD P r w)) ↔
          D * J - (D * J - z t (rowPerm hD P r w)) ≤ r.val := fun r ↦ by
        rw [Nat.sub_sub_self (zle _ _), not_lt]
      simp only [e]
      rw [card_rev (fun r ↦ D * J - z t (rowPerm hD P r w)) fun r ↦ Nat.sub_le _ _]
      simp only [rowPerm_rev, hP])
    (fun t w ↦ by
      simp only [hb]
      rw [padRowsEnd_succ _ lo t w hA hlo,
        card_rev (fun r ↦ padRowsEnd (rowPerm hD P) lo t (rowPerm hD P r w) (hA := hA))
          fun r ↦ (padRowsEnd_bounds _ lo t _ _).2.trans hA]
      simp only [rowPerm_rev, hP])
    (by
      have : (∑ w : Fin N, (((D * J - z 0 w : ℕ) : ℝ) - b 0 w)) = K := by
        rw [← sob, Nat.cast_sum]
        exact sum_congr rfl fun w _ ↦ (Nat.cast_sub (hbo 0 w)).symm
      rw [this]; exact hK)
  have cast : (∑ w : Fin N, (((D * J - z 0 w : ℕ) : ℝ) - b 0 w)) = K := by
    rw [← sob, Nat.cast_sum]
    exact sum_congr rfl fun w _ ↦ (Nat.cast_sub (hbo 0 w)).symm
  rw [cast] at ex
  refine le_trans ?_ ex
  rw [card_wire (route (rowPerm hD P) T), Nat.cast_sum]
  refine sum_le_sum fun w _ ↦ ?_
  have c : #{r : Fin (D * J) | (wire r (route (rowPerm hD P) T r w)).val < N * h ∧
      (blockNet sorter merger (rowPerm hD P) T).exec v (wire r (route (rowPerm hD P) T r w)) =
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
  push_cast
  rcases le_total (z T w) h with a | a
  · rw [Nat.cast_sub a]
    exact le_max_of_le_left (by linarith)
  · rw [Nat.sub_eq_zero_of_le a, Nat.cast_zero]
    exact le_max_right _ _

/-- The block network with `lo` wires of padding at each end is a `(γ, ε)`-separator on the `n`
    wires between them. The mixing runs at the block threshold `γb ≥ γ n / (D J N)`, and the
    threshold row `h` covers the first `lo + ⌊γ n⌋` wires. -/
theorem padNet_isSeparator (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε γ γb σ : ℝ} (hβ : spectralGap G ≤ β)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hγb0 : 0 < γb) (hγb2 : γb ≤ 1 / 2) (hσ : 0 ≤ σ)
    (T lo : ℕ) (hA : lo / N + 1 ≤ D * J)
    (hT : (1 - γb) * β ^ (2 * T) + 2 * ε * T * (D + 1) / (D * J) +
      4 * ε * ((lo / N : ℕ) + 1) / (D * J) + 4 * ε * σ ≤ 4 * ε ^ 2 * γb)
    {n : ℕ} (hn : lo + n + lo = D * J * N) (hγb : γ * n ≤ γb * (D * J * N))
    {h : ℕ} (hh : (γb - σ) * (D * J) ≤ h) (hhR : h ≤ D * J) (hhn : N * h ≤ lo + ⌊γ * n⌋₊) :
    IsSeparator ((blockNet sorter merger (rowPerm hD P) T).window lo n) γ ε := by
  intro v
  set B := blockNet sorter merger (rowPerm hD P) T
  have hle : lo + n ≤ D * J * N := by omega
  have hlo : lo ≤ D * J * N := by omega
  have wv : ∀ i : Fin n, (windowWire lo hle i).val = lo + i.val := fun _ ↦ rfl
  have hK : ∀ γ' : ℝ, 0 ≤ γ' → γ' ≤ γ → (⌊γ' * (n : ℝ)⌋₊ : ℝ) ≤ γb * (D * J * N) :=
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
    set V : Fin (D * J * N) → Bool := padBool lo n (g ∘ v)
    have b := blockNet_zeros_pad_le_gen G hD hJ P hP hs hm hβ hε hε2 hγb0 hγb2 hσ T lo hA hlo hT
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
    set V : Fin (D * J * N) → Bool := padBool lo n (g ∘ v)
    have hh' : ((D * J - h : ℕ) : ℝ) ≤ (1 - (γb - σ)) * (D * J) := by
      rw [Nat.cast_sub hhR]; push_cast; linarith
    have b := blockNet_ones_pad_le_gen G hD hJ P hP hs hm hβ hε hε2 hγb0 hγb2 hσ T lo hA hlo hT
      hh' (Nat.sub_le _ _) V (fun x hx ↦ (padBool_padded lo _).2 x (by omega)) (K := k)
      (by rw [countOnes_padBool hle, ok]; omega) (hK γ' hγ' hγ'γ)
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (windowWire lo hle) ?_
      fun a _ b _ e ↦ windowWire_inj.mp e)) (b.trans (hεk γ' hγ'))
    intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    have e : N * (D * J - h) = D * J * N - N * h := by rw [Nat.mul_sub]; ring_nf
    refine ⟨by rw [wv, e]; omega, ?_⟩
    rw [window_exec hle B V (g ∘ v) (padBool_padded lo _) (padBool_window hle _),
      ← ComparatorNetwork.exec_comp_monotone _ hg]
    simp only [Function.comp, g, decide_eq_true_eq]
    exact hi.2

end
