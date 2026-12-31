module
/-
  # The Block Halver

  An `ε`-halver from an expander with `N` vertices and constant degree `D`, whose edge labels are
  permutations of the vertices. Each vertex sorts a block of `D * J` wires, then `T` times the
  blocks are rerouted along the edges and merged. The depth is that of one sorter and `T` mergers
  on `D * J` wires, independent of `N`.

  Key results:
  - `blockNet_initial`, `blockNet_final`: few small (large) values end in the bottom (top) half
  - `blockNet_isEpsilonHalver`

  The construction is our own; we have not found it in the literature.
-/

public import AKS.Halver.BlockNet
public import AKS.Halver.BlockMixing

@[expose] public section

open Finset BigOperators

variable {N D J : ℕ}

/-- Row `r` follows edge label `r % D`. -/
def rowPerm (hD : 0 < D) (P : Fin D → Equiv.Perm (Fin N)) (r : Fin (D * J)) :
    Equiv.Perm (Fin N) := P ⟨r.val % D, Nat.mod_lt _ hD⟩

/-! **Wires as Rows and Blocks** -/

/-- Count wires by their row and their block at round `t`. -/
theorem card_wire {R : ℕ} (U : Fin R → Equiv.Perm (Fin N)) (q : Fin (R * N) → Prop)
    [DecidablePred q] : #{x | q x} = ∑ w : Fin N, #{r | q (wire r (U r w))} := by
  have h : ∀ r, ∑ w, (if q (wire r (U r w)) then 1 else 0) =
      ∑ w, if q (wire r w) then 1 else 0 := fun r ↦
    Equiv.sum_comp (U r) fun w ↦ if q (wire r w) then 1 else 0
  simp only [card_filter]
  rw [sum_comm]
  simp only [h]
  rw [← Fintype.sum_prod_type' (fun r w ↦ if q (wire r w) then 1 else 0)]
  exact (Equiv.sum_comp finProdFinEquiv fun x ↦ if q x then 1 else 0).symm

theorem le_wire {R h : ℕ} (r : Fin R) (u : Fin N) : N * h ≤ (wire r u).val ↔ h ≤ r.val := by
  rw [wire_val]
  have := u.isLt
  constructor
  · intro a
    by_contra b
    have := Nat.mul_le_mul_left N (show r.val + 1 ≤ h by omega)
    rw [Nat.mul_add_one] at this
    omega
  · intro a
    exact (Nat.mul_le_mul_left N a).trans (by omega)

/-! **0-1 Inputs** -/

variable {sorter merger : ComparatorNetwork (D * J)}

/-- For a 0-1 input with at most half zeros, few zeros end in the bottom half. -/
theorem blockNet_zeros_le (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (T : ℕ)
    (hT : β ^ (2 * T) + 4 * ε * T * (D - 1) / (D * J) ≤ 4 * ε ^ 2) {h : ℕ} (hh : D * J = 2 * h)
    (v : Fin (D * J * N) → Bool) (hK : countZeros v ≤ N * h) :
    (#{x | N * h ≤ x.val ∧ (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T).exec v x = false} : ℝ) ≤
      ε * countZeros v := by
  set z := zeros sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) v with hz
  have total : ∀ t, ∑ w : Fin N, z t w = countZeros v := fun t ↦ by
    rw [← countZeros_exec (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) t) v, countZeros,
      card_wire (route (fun _ ↦ rowPerm hD P) t)]
    rfl
  have zle : ∀ t w, z t w ≤ D * J := fun t w ↦
    countZeros_le _
  have ex := block_excess_le G hD hJ hβ hε hε2 T hT (Equiv.refl _) z (zle 0)
    (fun t w ↦ by
      rw [hz, zeros_succ hs (fun _ ↦ hm)]
      simp only [rowPerm, hP]
      rfl)
    (by
      rw [total]
      calc _ ≤ 2 * (N * h) := Nat.mul_le_mul_left 2 hK
        _ = _ := by rw [hh]; ring)
  have cast : (∑ w : Fin N, (z 0 w : ℝ)) = countZeros v := by rw [← total 0]; push_cast; rfl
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

/-- For a 0-1 input with at most half ones, few ones end in the top half. This is
    `blockNet_zeros_le` with the order of the rows reversed. -/
theorem blockNet_ones_le (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (T : ℕ)
    (hT : β ^ (2 * T) + 4 * ε * T * (D - 1) / (D * J) ≤ 4 * ε ^ 2) {h : ℕ} (hh : D * J = 2 * h)
    (v : Fin (D * J * N) → Bool) (hK : countOnes v ≤ N * h) :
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
  have ex := block_excess_le G hD hJ hβ hε hε2 T hT Fin.revPerm (fun t w ↦ D * J - z t w)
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
      rw [total]
      calc _ ≤ 2 * (N * h) := Nat.mul_le_mul_left 2 hK
        _ = _ := by rw [hh]; ring)
  have cast : (∑ w : Fin N, ((D * J - z 0 w : ℕ) : ℝ)) = countOnes v := by
    rw [← total 0, Nat.cast_sum]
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

theorem card_perm_val {n : ℕ} (v : Equiv.Perm (Fin n)) (q : ℕ → Prop) [DecidablePred q] :
    #{i | q (v i).val} = #{x ∈ range n | q x} := by
  rw [card_equiv v (t := {x : Fin n | q x.val}) fun i ↦ by simp, ← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  exact ⟨by rintro ⟨r, hr, rfl⟩; exact ⟨r.isLt, hr⟩, fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩

/-- `EpsilonFinalHalved` in terms of values, the converse of `EpsilonFinalHalved.val_bound`. -/
theorem epsilonFinalHalved_of_val {n m : ℕ} (hn : n = 2 * m) {w : Fin n → Fin n} {ε : ℝ}
    (b : ∀ k ≤ m, (#{x : Fin n | x.val < m ∧ n - k ≤ (w x).val} : ℝ) ≤ ε * k) :
    EpsilonFinalHalved w ε := by
  unfold EpsilonFinalHalved
  show ∀ k : ℕ, k ≤ Fintype.card (Fin n)ᵒᵈ / 2 →
    ((univ.filter (fun pos : (Fin n)ᵒᵈ ↦
      Fintype.card (Fin n)ᵒᵈ / 2 ≤ @rank (Fin n)ᵒᵈ _ _ pos ∧
      @rank (Fin n)ᵒᵈ _ _ (w pos) < k)).card : ℝ) ≤ ε * k
  intro k hk
  have half : n / 2 = m := by omega
  simp only [Fintype.card_orderDual, Fintype.card_fin, half] at hk ⊢
  simp_rw [rank_fin_od, rank_fin_od_apply]
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun x ↦ OrderDual.ofDual x) ?_
    fun _ _ _ _ e ↦ e)) (b k hk)
  intro x hx
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
  have e1 : (OrderDual.ofDual x).val = x.val := rfl
  have e2 : (w (OrderDual.ofDual x)).val = (w x).val := rfl
  have l1 := (OrderDual.ofDual x).isLt
  have l2 := (w x).isLt
  omega

theorem blockNet_isEpsilonHalver (G : RegularGraph N D) (hD : 0 < D) (hJ : 0 < J)
    (P : Fin D → Equiv.Perm (Fin N)) (hP : ∀ i v, P i v = G.neighbor v i)
    (hs : ∀ v : Fin (D * J) → Bool, Monotone (sorter.exec v))
    (hm : MergesRows merger (rowPerm hD P)) {β ε : ℝ} (hβ : spectralGap G ≤ β) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (T : ℕ)
    (hT : β ^ (2 * T) + 4 * ε * T * (D - 1) / (D * J) ≤ 4 * ε ^ 2) {h : ℕ} (hh : D * J = 2 * h) :
    IsEpsilonHalver (blockNet sorter (fun _ ↦ merger) (fun _ ↦ rowPerm hD P) T) ε := by
  intro v
  have size : D * J * N / 2 = N * h := by
    rw [hh, Nat.mul_assoc, Nat.mul_div_cancel_left _ two_pos, Nat.mul_comm]
  have size2 : D * J * N = 2 * (N * h) := by rw [hh]; ring
  constructor
  · intro k hk
    simp only [Fintype.card_fin, size] at hk ⊢
    simp only [rank_fin_val]
    let g : Fin (D * J * N) → Bool := fun x ↦ decide (k ≤ x.val)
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
    have b := blockNet_zeros_le G hD hJ P hP hs hm hβ hε hε2 T hT hh (g ∘ v) (by rw [zk]; exact hk)
    rw [zk, ← ComparatorNetwork.exec_comp_monotone _ hg] at b
    simpa only [Function.comp, g, decide_eq_false_iff_not, not_le] using b
  · refine epsilonFinalHalved_of_val size2 fun k hk ↦ ?_
    let g : Fin (D * J * N) → Bool := fun x ↦ decide (D * J * N - k ≤ x.val)
    have hg : Monotone g := fun a b ab ↦ by
      simp only [g, Bool.le_iff_imp, decide_eq_true_eq]
      exact fun h ↦ h.trans ab
    have ok : countOnes (g ∘ v) = k := by
      simp only [countOnes, Function.comp, g, decide_eq_true_eq]
      rw [card_perm_val v (D * J * N - k ≤ ·)]
      have : {x ∈ range (D * J * N) | D * J * N - k ≤ x} = Ico (D * J * N - k) (D * J * N) := by
        ext x
        simp only [mem_filter, mem_range, mem_Ico]
        omega
      rw [this, Nat.card_Ico]
      omega
    have b := blockNet_ones_le G hD hJ P hP hs hm hβ hε hε2 T hT hh (g ∘ v) (by rw [ok]; exact hk)
    rw [ok, ← ComparatorNetwork.exec_comp_monotone _ hg] at b
    simp only [Function.comp, g, decide_eq_true_eq] at b
    exact b

end
