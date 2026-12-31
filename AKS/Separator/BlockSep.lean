module
/-
  # The Block Separator

  A `(γ, ε)`-separator from one block network: the block halver's network, with the mixing
  bound taken at threshold `γ` (`block_excess_le_gen`) instead of `1 / 2`. Each vertex of an
  expander sorts a block of `D * J` wires, then `T` times the blocks are rerouted along the edges
  and merged. Few of the `k ≤ γ n` smallest values end beyond the first `⌊γ n⌋` positions.

  Key results:
  - `blockNet_zeros_le_gen`, `blockNet_ones_le_gen`: few zeros (ones) beyond a threshold row
  - `blockNet_isSeparator`

  The construction is our own (see `AKS/Halver/BlockHalver.lean`).
-/

public import AKS.Halver.BlockHalver
public import AKS.Separator.BlockMixing
public import AKS.Separator.Defs

@[expose] public section

open Finset BigOperators

variable {N D J : ℕ}
variable {sorter merger : ComparatorNetwork (D * J)}

theorem blockNet_zeros_le_gen (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε γ σ : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hγ0 : 0 < γ) (hγ2 : γ ≤ 1 / 2) (hσ : 0 ≤ σ) (T : ℕ)
    (hT : (1 - γ) * β ^ (2 * T) + 2 * ε * T * (D - 1) / (D * J) + 4 * ε * σ ≤ 4 * ε ^ 2 * γ)
    {h : ℕ} (hh : (γ - σ) * (D * J) ≤ h)
    (v : Fin (D * J * N) → Bool) (hK : (countZeros v : ℝ) ≤ γ * (D * J * N)) :
    (#{x | N * h ≤ x.val ∧ (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T).exec v x = false} : ℝ) ≤
      ε * countZeros v := by
  set z := zeros sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) v with hz
  have total : ∀ t, ∑ w : Fin N, z t w = countZeros v := fun t ↦ by
    rw [← countZeros_exec (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) t) v, countZeros,
      card_wire (route (fun _ ↦ rowPerm hD P) t)]
    rfl
  have zle : ∀ t w, z t w ≤ D * J := fun t w ↦
    countZeros_le _
  have ex := block_excess_le_gen G hD hJ hβ hε hε2 hγ0 hγ2 hσ T hT (Equiv.refl _) z (zle 0)
    (fun t w ↦ by
      rw [hz, zeros_succ hs (fun _ ↦ hm)]
      simp only [rowPerm, hP]
      rfl)
    (by
      have : (∑ w : Fin N, (z 0 w : ℝ)) = countZeros v := by rw [← total 0]; push_cast; rfl
      rw [this]; exact hK)
  have cast : (∑ w : Fin N, (z 0 w : ℝ)) = countZeros v := by rw [← total 0]; push_cast; rfl
  rw [cast] at ex
  refine le_trans ?_ ex
  rw [card_wire (route (fun _ ↦ rowPerm hD P) T)]
  push_cast
  refine sum_le_sum fun w _ ↦ ?_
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
  rcases le_total h (z T w) with a | a
  · rw [Nat.cast_sub a]
    exact le_max_of_le_left (by linarith)
  · rw [Nat.sub_eq_zero_of_le a, Nat.cast_zero]
    exact le_max_right _ _

/-- For a 0-1 input with few ones, few ones end in the top rows: `blockNet_zeros_le_gen`
    with the order of the rows reversed. -/
theorem blockNet_ones_le_gen (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε γ σ : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hγ0 : 0 < γ) (hγ2 : γ ≤ 1 / 2) (hσ : 0 ≤ σ) (T : ℕ)
    (hT : (1 - γ) * β ^ (2 * T) + 2 * ε * T * (D - 1) / (D * J) + 4 * ε * σ ≤ 4 * ε ^ 2 * γ)
    {h : ℕ} (hh : (h : ℝ) ≤ (1 - (γ - σ)) * (D * J)) (hhR : h ≤ D * J)
    (v : Fin (D * J * N) → Bool) (hK : (countOnes v : ℝ) ≤ γ * (D * J * N)) :
    (#{x | x.val < N * h ∧ (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T).exec v x = true} : ℝ) ≤
      ε * countOnes v := by
  set z := zeros sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) v with hz
  have zle : ∀ t w, z t w ≤ D * J := fun t w ↦
    countZeros_le _
  have out : ∀ t (r : Fin (D * J)) w,
      (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) t).exec v (wire r (route (fun _ ↦ rowPerm hD P) t r w)) =
        true ↔ z t w ≤ r.val := fun t r w ↦ by
    rw [← not_lt, ← Bool.not_eq_false]
    exact not_congr ((blockOut_monotone hs (fun _ ↦ hm) v t w).eq_false_iff_lt r)
  have ones : ∀ a, a ≤ D * J → #{r : Fin (D * J) | a ≤ r.val} = D * J - a := fun a _ ↦ by
    rw [← card_map Fin.valEmbedding, ← Nat.card_Ico]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    exact ⟨by rintro ⟨r, hr, rfl⟩; exact ⟨hr, r.isLt⟩, fun hx ↦ ⟨⟨x, hx.2⟩, hx.1, rfl⟩⟩
  have total : ∀ t, ∑ w : Fin N, (D * J - z t w) = countOnes v := fun t ↦ by
    rw [← network_preserves_countOnes (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) t) v, countOnes,
      card_wire (route (fun _ ↦ rowPerm hD P) t)]
    refine sum_congr rfl fun w _ ↦ ?_
    simp only [out]
    exact (ones _ (zle t w)).symm
  have ex := block_excess_le_gen G hD hJ hβ hε hε2 hγ0 hγ2 hσ T hT Fin.revPerm (fun t w ↦ D * J - z t w)
    (fun w ↦ Nat.sub_le _ _)
    (fun t w ↦ by
      have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin (D * J))))
        fun r ↦ r.val < z t (rowPerm hD P r w)
      rw [card_univ, Fintype.card_fin] at c
      have zs : z (t + 1) w = _ := zeros_succ hs (fun _ ↦ hm) v t w
      rw [zs]
      refine (Nat.sub_eq_of_eq_add' c.symm).trans ?_
      refine card_equiv Fin.revPerm fun r ↦ ?_
      simp only [mem_filter, mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev, not_lt]
      have label : Fin.rev (⟨(D * J - (r.val + 1)) % D, Nat.mod_lt _ hD⟩ : Fin D) =
          ⟨r.val % D, Nat.mod_lt _ hD⟩ := by
        apply Fin.ext
        rw [Fin.val_rev]
        change D - ((D * J - (r.val + 1)) % D + 1) = r.val % D
        rw [Nat.mul_sub_mod r.isLt]
        have := Nat.mod_lt r.val hD
        omega
      rw [label, ← hP]
      have := zle t (rowPerm hD P r w)
      have := r.isLt
      change z t (rowPerm hD P r w) ≤ r.val ↔ _ < D * J - z t (rowPerm hD P r w)
      omega)
    (by
      have : (∑ w : Fin N, ((D * J - z 0 w : ℕ) : ℝ)) = countOnes v := by
        rw [← total 0, Nat.cast_sum]
      rw [this]; exact hK)
  have cast : (∑ w : Fin N, ((D * J - z 0 w : ℕ) : ℝ)) = countOnes v := by
    rw [← total 0, Nat.cast_sum]
  rw [cast] at ex
  refine le_trans ?_ ex
  rw [card_wire (route (fun _ ↦ rowPerm hD P) T), Nat.cast_sum]
  refine sum_le_sum fun w _ ↦ ?_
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
      exact ⟨⟨x, by have := hx.2; omega⟩, ⟨not_le.mpr hx.2, hx.1⟩, rfl⟩
  rw [c, Nat.cast_sub (zle T w)]
  push_cast
  rcases le_total (z T w) h with a | a
  · rw [Nat.cast_sub a]
    exact le_max_of_le_left (by linarith)
  · rw [Nat.sub_eq_zero_of_le a, Nat.cast_zero]
    exact le_max_right _ _

/-! **The Separator** -/

/-- `SepFinal` in terms of positions and values: few of the `⌊γ' n⌋` largest values end before
    position `n - ⌊γ n⌋`. -/
theorem sepFinal_of_val {n : ℕ} {w : Fin n → Fin n} {γ ε : ℝ}
    (b : ∀ γ' : ℝ, 0 ≤ γ' → γ' ≤ γ →
      (#{x : Fin n | x.val + ⌊γ * n⌋₊ < n ∧ n - ⌊γ' * n⌋₊ ≤ (w x).val} : ℝ) ≤ ε * γ' * n) :
    SepFinal w γ ε := by
  unfold SepFinal SepInitial
  show ∀ γ' : ℝ, 0 ≤ γ' → γ' ≤ γ →
    ((univ.filter (fun pos : (Fin n)ᵒᵈ ↦
      ⌊γ * ↑(Fintype.card (Fin n)ᵒᵈ)⌋₊ ≤ @rank (Fin n)ᵒᵈ _ _ pos ∧
      @rank (Fin n)ᵒᵈ _ _ (w pos) < ⌊γ' * ↑(Fintype.card (Fin n)ᵒᵈ)⌋₊)).card : ℝ) ≤
        ε * γ' * ↑(Fintype.card (Fin n)ᵒᵈ)
  intro γ' hγ' hγ'γ
  simp only [Fintype.card_orderDual, Fintype.card_fin]
  simp_rw [rank_fin_od, rank_fin_od_apply]
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun x ↦ OrderDual.ofDual x) ?_
    fun _ _ _ _ e ↦ e)) (b γ' hγ' hγ'γ)
  intro x hx
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
  have e1 : (OrderDual.ofDual x).val = x.val := rfl
  have e2 : (w (OrderDual.ofDual x)).val = (w x).val := rfl
  have l1 := (OrderDual.ofDual x).isLt
  have l2 := (w x).isLt
  omega

/-- One block network is a `(γ, ε)`-separator: the block halver with the mixing bound taken at
    threshold `γ`. The threshold row `h` absorbs the rounding of `⌊γ n⌋` into `σ`. -/
theorem blockNet_isSeparator (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε γ σ : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hγ0 : 0 < γ) (hγ2 : γ ≤ 1 / 2) (hσ : 0 ≤ σ) (T : ℕ)
    (hT : (1 - γ) * β ^ (2 * T) + 2 * ε * T * (D - 1) / (D * J) + 4 * ε * σ ≤ 4 * ε ^ 2 * γ)
    {h : ℕ} (hh : (γ - σ) * (D * J) ≤ h) (hhR : h ≤ D * J)
    (hhn : N * h ≤ ⌊γ * ((D * J * N : ℕ) : ℝ)⌋₊) :
    IsSeparator (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T) γ ε := by
  intro v
  have hfl : ∀ γ' : ℝ, 0 ≤ γ' → γ' ≤ γ → (⌊γ' * ((D * J * N : ℕ) : ℝ)⌋₊ : ℝ) ≤ γ * (D * J * N) := fun γ' h0 h1 ↦ by
    calc (⌊γ' * ((D * J * N : ℕ) : ℝ)⌋₊ : ℝ) ≤ γ' * ((D * J * N : ℕ) : ℝ) := Nat.floor_le (by positivity)
      _ ≤ γ * ((D * J * N : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hεk : ∀ γ' : ℝ, 0 ≤ γ' → ε * (⌊γ' * ((D * J * N : ℕ) : ℝ)⌋₊ : ℝ) ≤ ε * γ' * ((D * J * N : ℕ) : ℝ) := fun γ' h0 ↦ by
    rw [mul_assoc ε]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg h0 (Nat.cast_nonneg _))) hε.le
  constructor
  · intro γ' hγ' hγ'γ
    simp only [Fintype.card_fin, rank_fin_val]
    set k := ⌊γ' * ((D * J * N : ℕ) : ℝ)⌋₊
    let g : Fin (D * J * N) → Bool := fun x ↦ decide (k ≤ x.val)
    have hg : Monotone g := fun a b ab ↦ by
      simp only [g, Bool.le_iff_imp, decide_eq_true_eq]
      exact fun h ↦ h.trans ab
    have zk : countZeros (g ∘ v) = k := by
      simp only [countZeros, Function.comp, g, decide_eq_false_iff_not, not_le]
      rw [card_perm_val v (· < k)]
      have hk : k ≤ (D * J * N) := by
        have := hfl γ' hγ' hγ'γ
        have : (k : ℝ) ≤ ((D * J * N : ℕ) : ℝ) := by
          refine this.trans ?_
          push_cast
          nlinarith [show (0 : ℝ) ≤ D * J * N by positivity]
        exact_mod_cast this
      refine Eq.trans ?_ (card_range k)
      congr 1
      ext x
      simp only [mem_filter, mem_range]
      omega
    have b := blockNet_zeros_le_gen G hD hJ P hP hs hm hβ hε hε2 hγ0 hγ2 hσ T hT hh (g ∘ v)
      (by rw [zk]; exact hfl γ' hγ' hγ'γ)
    rw [zk, ← ComparatorNetwork.exec_comp_monotone _ hg] at b
    simp only [Function.comp, g, decide_eq_false_iff_not, not_le] at b
    refine le_trans (Nat.cast_le.mpr (card_le_card fun x hx ↦ ?_)) (b.trans (hεk γ' hγ'))
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨hhn.trans hx.1, hx.2⟩
  · refine sepFinal_of_val fun γ' hγ' hγ'γ ↦ ?_
    set k := ⌊γ' * ((D * J * N : ℕ) : ℝ)⌋₊
    have hk : k ≤ (D * J * N) := by
      have := hfl γ' hγ' hγ'γ
      have : (k : ℝ) ≤ ((D * J * N : ℕ) : ℝ) := by
        refine this.trans ?_
        push_cast
        nlinarith [show (0 : ℝ) ≤ D * J * N by positivity]
      exact_mod_cast this
    let g : Fin (D * J * N) → Bool := fun x ↦ decide ((D * J * N) - k ≤ x.val)
    have hg : Monotone g := fun a b ab ↦ by
      simp only [g, Bool.le_iff_imp, decide_eq_true_eq]
      exact fun h ↦ h.trans ab
    have ok : countOnes (g ∘ v) = k := by
      simp only [countOnes, Function.comp, g, decide_eq_true_eq]
      rw [card_perm_val v ((D * J * N) - k ≤ ·)]
      have : {x ∈ range (D * J * N) | (D * J * N) - k ≤ x} = Ico ((D * J * N) - k) (D * J * N) := by
        ext x
        simp only [mem_filter, mem_range, mem_Ico]
        omega
      rw [this, Nat.card_Ico]
      omega
    have hh' : ((D * J - h : ℕ) : ℝ) ≤ (1 - (γ - σ)) * (D * J) := by
      rw [Nat.cast_sub hhR]; push_cast; linarith
    have b := blockNet_ones_le_gen G hD hJ P hP hs hm hβ hε hε2 hγ0 hγ2 hσ T hT hh'
      (Nat.sub_le _ _) (g ∘ v) (by rw [ok]; exact hfl γ' hγ' hγ'γ)
    rw [ok, ← ComparatorNetwork.exec_comp_monotone _ hg] at b
    simp only [Function.comp, g, decide_eq_true_eq] at b
    refine le_trans (Nat.cast_le.mpr (card_le_card fun x hx ↦ ?_)) (b.trans (hεk γ' hγ'))
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨?_, hx.2⟩
    have : N * (D * J - h) = D * J * N - N * h := by rw [Nat.mul_sub]; ring_nf
    rw [this]
    omega

end
