module
/-
  # The Padded Block Halver

  The block halver on `D * J * N` wires, cut down to the window of `n` wires between `lo` wires of
  `⊥` padding at the start and `lo` wires of `⊤` padding at the end. It is an `ε`-halver on its
  `n` wires as long as `A = lo / N` rows of padding fit into the condition on the parameters
  (`padNet_isEpsilonHalver`). This gives halvers at every even size from one expander.

  Key results:
  - `blockNet_zeros_pad_le`, `blockNet_ones_pad_le`: the halver bounds for the real wires
  - `padNet_isEpsilonHalver`
-/

public import AKS.Halver.BlockPadNet

@[expose] public section

open Finset BigOperators

variable {N D J : ℕ} {sorter merger : ComparatorNetwork (D * J)}

/-- Few real zeros end in the bottom half. The padding is the first `lo` wires, which are zeros. -/
theorem blockNet_zeros_pad_le (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (T lo : ℕ) (hA : lo / N + 1 ≤ D * J) (hlo : lo ≤ D * J * N)
    (hT : β ^ (2 * T) + 4 * ε * T * (D + 1) / (D * J) + 8 * ε * ((lo / N : ℕ) + 1) / (D * J) ≤
      4 * ε ^ 2) {h : ℕ} (hh : D * J = 2 * h)
    (v : Fin (D * J * N) → Bool) (hv : ∀ x : Fin (D * J * N), x.val < lo → v x = false) {K : ℕ}
    (hKz : countZeros v = lo + K) (hK : 2 * K ≤ D * J * N) :
    (#{x | N * h ≤ x.val ∧ (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T).exec v x = false} : ℝ) ≤
      ε * K := by
  set z := zeros sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) v with hz
  set a : ℕ → Fin N → ℕ := fun t w ↦ padRows (fun _ ↦ rowPerm hD P) lo t w (hA := hA) with ha
  have pv : Padded lo (D * J * N - lo) v := ⟨hv, fun x hx ↦ by have := x.isLt; omega⟩
  have total : ∀ t, ∑ w : Fin N, z t w = countZeros v := fun t ↦ by
    rw [← countZeros_exec (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) t) v, countZeros,
      card_wire (route (fun _ ↦ rowPerm hD P) t)]
    rfl
  have zle : ∀ t w, z t w ≤ D * J := fun t w ↦ countZeros_le _
  have haz : ∀ t w, a t w ≤ z t w := fun t w ↦ by
    simp only [ha]
    rw [← padRows_eq_card (fun _ ↦ rowPerm hD P) lo t w hA, hz]
    unfold zeros countZeros blockOut
    refine card_le_card fun r hr ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact (pv.exec (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) t)).1 _ hr
  have sa : ∀ t, ∑ w, a t w = lo := fun t ↦ sum_padRows _ lo t hA hlo
  have sza : ∑ w, (z 0 w - a 0 w) = K := by
    rw [sum_tsub_distrib _ fun w _ ↦ haz 0 w, total, sa, hKz, Nat.add_sub_cancel_left]
  have ex := block_excess_pad_le G hD hJ hβ hε hε2 T (lo / N) hA (by exact_mod_cast hT)
    (Equiv.refl _) z a (zle 0) (haz 0) (fun w ↦ padRows_bounds _ lo 0 w _)
    (fun t w ↦ by
      rw [hz, zeros_succ hs (fun _ ↦ hm)]
      simp only [rowPerm, hP]
      rfl)
    (fun t w ↦ by
      simp only [ha]
      rw [padRows_succ _ lo t w hA]
      simp only [rowPerm, hP]
      rfl)
    (by rw [sza]; exact hK)
  have cast : (∑ w : Fin N, ((z 0 w : ℝ) - a 0 w)) = K := by
    rw [← sza, Nat.cast_sum]
    exact sum_congr rfl fun w _ ↦ (Nat.cast_sub (haz 0 w)).symm
  rw [cast] at ex
  refine le_trans (le_of_eq ?_) ex
  rw [card_wire (route (fun _ ↦ rowPerm hD P) T)]
  push_cast
  refine sum_congr rfl fun w _ ↦ ?_
  have c : #{r : Fin (D * J) | N * h ≤ (wire r (route (fun _ ↦ rowPerm hD P) T r w)).val ∧
      (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T).exec v (wire r (route (fun _ ↦ rowPerm hD P) T r w)) =
        false} = z T w - h := by
    have e : ∀ r : Fin (D * J), (N * h ≤ (wire r (route (fun _ ↦ rowPerm hD P) T r w)).val ∧
        (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T).exec v (wire r (route (fun _ ↦ rowPerm hD P) T r w)) =
          false) ↔ (h ≤ r.val ∧ r.val < z T w) := fun r ↦ by
      rw [le_wire]
      exact and_congr_right fun _ ↦ (blockOut_monotone hs (fun _ ↦ hm) v T w).eq_false_iff_lt r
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
  have hh' : (D : ℝ) * J / 2 = h := by
    have : (D : ℝ) * J = 2 * h := by exact_mod_cast hh
    rw [this]; ring
  rw [hh']
  rcases le_total h (z T w) with a | a
  · rw [Nat.cast_sub a, max_eq_left]
    exact sub_nonneg.mpr (by exact_mod_cast a)
  · rw [Nat.sub_eq_zero_of_le a, Nat.cast_zero, max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast a)

/-- Row `rev r` follows the reversed label of row `r`. -/
theorem rowPerm_rev (hD : 0 < D) (P : Fin D → Equiv.Perm (Fin N)) (r : Fin (D * J)) :
    rowPerm hD P (Fin.rev r) = P (Fin.revPerm ⟨r.val % D, Nat.mod_lt _ hD⟩) := by
  unfold rowPerm
  congr 1
  apply Fin.ext
  rw [Fin.revPerm_apply]
  change (Fin.rev r).val % D = (Fin.rev (⟨r.val % D, Nat.mod_lt _ hD⟩ : Fin D)).val
  rw [Fin.val_rev, Fin.val_rev]
  exact Nat.mul_sub_mod r.isLt

/-- Few real ones end in the top half. The padding is the last `lo` wires, which are ones. -/
theorem blockNet_ones_pad_le (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (T lo : ℕ) (hA : lo / N + 1 ≤ D * J) (hlo : lo ≤ D * J * N)
    (hT : β ^ (2 * T) + 4 * ε * T * (D + 1) / (D * J) + 8 * ε * ((lo / N : ℕ) + 1) / (D * J) ≤
      4 * ε ^ 2) {h : ℕ} (hh : D * J = 2 * h)
    (v : Fin (D * J * N) → Bool) (hv : ∀ x : Fin (D * J * N), D * J * N - lo ≤ x.val → v x = true)
    {K : ℕ} (hKo : countOnes v = lo + K) (hK : 2 * K ≤ D * J * N) :
    (#{x | x.val < N * h ∧ (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T).exec v x = true} : ℝ) ≤
      ε * K := by
  set z := zeros sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) v with hz
  set b : ℕ → Fin N → ℕ := fun t w ↦ padRowsEnd (fun _ ↦ rowPerm hD P) lo t w (hA := hA) with hb
  have pv : Padded 0 (D * J * N - lo) v := ⟨fun x hx ↦ absurd hx (Nat.not_lt_zero _),
    fun x hx ↦ hv x (by omega)⟩
  have zle : ∀ t w, z t w ≤ D * J := fun t w ↦ countZeros_le _
  have out : ∀ t (r : Fin (D * J)) w,
      (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) t).exec v (wire r (route (fun _ ↦ rowPerm hD P) t r w)) =
        true ↔ z t w ≤ r.val := fun t r w ↦ by
    rw [← not_lt, ← Bool.not_eq_false]
    exact not_congr ((blockOut_monotone hs (fun _ ↦ hm) v t w).eq_false_iff_lt r)
  have ones : ∀ t w, #{r : Fin (D * J) | z t w ≤ r.val} = D * J - z t w := fun t w ↦ by
    have e := card_ge_sub (R := D * J) (D * J - z t w) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self (zle t w)] at e
  have total : ∀ t, ∑ w : Fin N, (D * J - z t w) = countOnes v := fun t ↦ by
    rw [← network_preserves_countOnes (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) t) v, countOnes,
      card_wire (route (fun _ ↦ rowPerm hD P) t)]
    refine sum_congr rfl fun w _ ↦ ?_
    simp only [out]
    exact (ones t w).symm
  have hbo : ∀ t w, b t w ≤ D * J - z t w := fun t w ↦ by
    simp only [hb]
    rw [← padRowsEnd_eq_card (fun _ ↦ rowPerm hD P) lo t w hA hlo, ← ones t w]
    refine card_le_card fun r hr ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [← out]
    exact (pv.exec (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) t)).2 _ (by omega)
  have sb : ∀ t, ∑ w, b t w = lo := fun t ↦ sum_padRowsEnd _ lo t hA hlo
  have sob : ∑ w, (D * J - z 0 w - b 0 w) = K := by
    rw [sum_tsub_distrib _ fun w _ ↦ hbo 0 w, total, sb, hKo, Nat.add_sub_cancel_left]
  have ex := block_excess_pad_le G hD hJ hβ hε hε2 T (lo / N) hA (by exact_mod_cast hT)
    Fin.revPerm (fun t w ↦ D * J - z t w) b (fun w ↦ Nat.sub_le _ _) (hbo 0)
    (fun w ↦ padRowsEnd_bounds _ lo 0 w _)
    (fun t w ↦ by
      have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin (D * J))))
        fun r ↦ r.val < z t (rowPerm hD P r w)
      rw [card_univ, Fintype.card_fin] at c
      rw [hz, zeros_succ hs (fun _ ↦ hm), ← hz]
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
        card_rev (fun r ↦ padRowsEnd (fun _ ↦ rowPerm hD P) lo t (rowPerm hD P r w) (hA := hA))
          fun r ↦ (padRowsEnd_bounds _ lo t _ _).2.trans hA]
      simp only [rowPerm_rev, hP])
    (by rw [sob]; exact hK)
  have cast : (∑ w : Fin N, (((D * J - z 0 w : ℕ) : ℝ) - b 0 w)) = K := by
    rw [← sob, Nat.cast_sum]
    exact sum_congr rfl fun w _ ↦ (Nat.cast_sub (hbo 0 w)).symm
  rw [cast] at ex
  refine le_trans (le_of_eq ?_) ex
  rw [card_wire (route (fun _ ↦ rowPerm hD P) T), Nat.cast_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  have c : #{r : Fin (D * J) | (wire r (route (fun _ ↦ rowPerm hD P) T r w)).val < N * h ∧
      (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T).exec v (wire r (route (fun _ ↦ rowPerm hD P) T r w)) =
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
      exact ⟨⟨x, by omega⟩, ⟨not_le.mpr hx.2, hx.1⟩, rfl⟩
  rw [c]
  have hh' : (D : ℝ) * J = 2 * h := by exact_mod_cast hh
  rw [Nat.cast_sub (zle T w)]
  push_cast
  rw [hh']
  rcases le_total (z T w) h with a | a
  · have : (z T w : ℝ) ≤ h := by exact_mod_cast a
    rw [Nat.cast_sub a, max_eq_left (by linarith)]
    ring
  · have : (h : ℝ) ≤ z T w := by exact_mod_cast a
    rw [Nat.sub_eq_zero_of_le a, Nat.cast_zero, max_eq_right (by linarith)]

/-! **The Halver** -/

theorem countZeros_padBool {M n lo : ℕ} (h : lo + n ≤ M) (u : Fin n → Bool) :
    countZeros (padBool (M := M) lo n u) = lo + countZeros u := by
  unfold countZeros
  rw [card_padBool h u false]
  have e0 : #{x : Fin M | lo + n ≤ x.val ∧ false = true} = 0 := by simp
  have e1 : #{x : Fin M | x.val < lo ∧ false = false} = lo := by
    simp only [and_true]
    exact card_val_lt lo (by omega)
  rw [e0, e1, add_zero]

theorem countOnes_padBool {M n lo : ℕ} (h : lo + n ≤ M) (u : Fin n → Bool) :
    countOnes (padBool (M := M) lo n u) = (M - (lo + n)) + countOnes u := by
  unfold countOnes
  rw [card_padBool h u true]
  have e0 : #{x : Fin M | x.val < lo ∧ true = false} = 0 := by simp
  have e := card_ge_sub (R := M) (M - (lo + n)) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self h] at e
  have e1 : #{x : Fin M | lo + n ≤ x.val ∧ true = true} = M - (lo + n) := by
    simp only [and_true]
    exact e
  rw [e0, e1, zero_add]

/-- The block halver with `lo` wires of padding at each end is an `ε`-halver on the `n` wires
    between them. -/
theorem padNet_isEpsilonHalver (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (T lo : ℕ) (hA : lo / N + 1 ≤ D * J)
    (hT : β ^ (2 * T) + 4 * ε * T * (D + 1) / (D * J) + 8 * ε * ((lo / N : ℕ) + 1) / (D * J) ≤
      4 * ε ^ 2) {h : ℕ} (hh : D * J = 2 * h) {n : ℕ} (hn : lo + n + lo = D * J * N) :
    IsEpsilonHalver ((blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T).window lo n) ε := by
  intro v
  set B := blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T
  have hle : lo + n ≤ D * J * N := by omega
  have hlo : lo ≤ D * J * N := by omega
  have hNh : D * J * N = 2 * (N * h) := by rw [hh]; ring
  set m := N * h - lo with hm_def
  have hm2 : n = 2 * m := by omega
  have half : n / 2 = m := by omega
  have wv : ∀ i : Fin n, (windowWire lo hle i).val = lo + i.val := fun _ ↦ rfl
  constructor
  · intro k hk
    simp only [Fintype.card_fin, half] at hk ⊢
    simp only [rank_fin_val]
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
    have b := blockNet_zeros_pad_le G hD hJ P hP hs hm hβ hε hε2 T lo hA hlo hT hh V
      (padBool_padded lo _).1 (K := k) (by rw [countZeros_padBool hle, zk]) (by omega)
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (windowWire lo hle) ?_
      fun a _ b _ e ↦ windowWire_inj.mp e)) b
    intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    refine ⟨by rw [wv]; omega, ?_⟩
    rw [window_exec hle B V (g ∘ v) (padBool_padded lo _) (padBool_window hle _),
      ← ComparatorNetwork.exec_comp_monotone _ hg]
    simp only [Function.comp, g, decide_eq_false_iff_not, not_le]
    exact hi.2
  · refine epsilonFinalHalved_of_val hm2 fun k hk ↦ ?_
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
    have b := blockNet_ones_pad_le G hD hJ P hP hs hm hβ hε hε2 T lo hA hlo hT hh V
      (fun x hx ↦ (padBool_padded lo _).2 x (by omega)) (K := k)
      (by rw [countOnes_padBool hle, ok]; omega) (by omega)
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (windowWire lo hle) ?_
      fun a _ b _ e ↦ windowWire_inj.mp e)) b
    intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    refine ⟨by rw [wv]; omega, ?_⟩
    rw [window_exec hle B V (g ∘ v) (padBool_padded lo _) (padBool_window hle _),
      ← ComparatorNetwork.exec_comp_monotone _ hg]
    simp only [Function.comp, g, decide_eq_true_eq]
    exact hi.2

end
