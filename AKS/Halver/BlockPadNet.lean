module
/-
  # Padding Rows in the Block Network

  With `lo` wires of padding at the start of the grid, the padding fills the top `A = lo / N` rows
  and the first `lo % N` columns of row `A`. In every round, block `x` then holds padding in
  exactly its top `padRows` rows, which is `A` or `A + 1`, and the padding follows the same rule
  as the zeros (`padRows_succ`). The same holds for the padding at the end, counted from the
  bottom (`padRowsEnd`).
-/

public import AKS.Halver.BlockHalver
public import AKS.Halver.BlockPad
public import AKS.Sort.Window

@[expose] public section

open Finset BigOperators

variable {N R : ℕ}

/-- The wires before `lo` are the top `lo / N` rows and the first `lo % N` columns of the next. -/
theorem wire_lt_iff (r : Fin R) (u : Fin N) (lo : ℕ) :
    (wire r u).val < lo ↔ r.val < lo / N ∨ (r.val = lo / N ∧ u.val < lo % N) := by
  rw [wire_val]
  have hu := u.isLt
  have hlo := Nat.div_add_mod lo N
  have hm := Nat.mod_lt lo (show 0 < N by omega)
  set A := lo / N
  set m := lo % N
  constructor
  · intro h
    by_contra c
    rw [not_or, not_and_or] at c
    rcases Nat.lt_or_ge A r.val with a | a
    · have := Nat.mul_le_mul_left N (show A + 1 ≤ r.val by omega)
      rw [Nat.mul_add_one] at this
      omega
    · have e : r.val = A := by omega
      rw [e] at h
      omega
  · rintro (a | ⟨a, b⟩)
    · have := Nat.mul_le_mul_left N (show r.val + 1 ≤ A by omega)
      rw [Nat.mul_add_one] at this
      omega
    · rw [a]
      omega

/-- The number of padding rows of block `x` in round `t`. -/
def padRows (P : ℕ → Fin R → Equiv.Perm (Fin N)) (lo t : ℕ) (x : Fin N) (hA : lo / N < R) : ℕ :=
  if (route P t ⟨lo / N, hA⟩ x).val < lo % N then lo / N + 1 else lo / N

theorem padRows_bounds (P : ℕ → Fin R → Equiv.Perm (Fin N)) (lo t : ℕ) (x : Fin N) (hA : lo / N < R) :
    lo / N ≤ padRows P lo t x (hA := hA) ∧ padRows P lo t x (hA := hA) ≤ lo / N + 1 := by
  unfold padRows
  split_ifs <;> omega

/-- Block `x` holds padding exactly in its top `padRows` rows. -/
theorem pad_iff (P : ℕ → Fin R → Equiv.Perm (Fin N)) (lo t : ℕ) (x : Fin N) (hA : lo / N < R)
    (r : Fin R) : (wire r (route P t r x)).val < lo ↔ r.val < padRows P lo t x (hA := hA) := by
  rw [wire_lt_iff]
  unfold padRows
  constructor
  · rintro (a | ⟨a, b⟩)
    · split_ifs <;> omega
    · have e : r = ⟨lo / N, hA⟩ := Fin.ext a
      subst e
      rw [ite_eq_left b]
      omega
  · intro a
    by_cases c : (route P t ⟨lo / N, hA⟩ x).val < lo % N
    · rw [ite_eq_left c] at a
      rcases Nat.lt_or_ge r.val (lo / N) with b | b
      · exact .inl b
      · have e : r = ⟨lo / N, hA⟩ := Fin.ext (show r.val = lo / N by omega)
        subst e
        exact .inr ⟨rfl, c⟩
    · rw [ite_eq_right c] at a
      exact .inl a

theorem padRows_eq_card (P : ℕ → Fin R → Equiv.Perm (Fin N)) (lo t : ℕ) (x : Fin N)
    (hA : lo / N + 1 ≤ R) :
    #{r : Fin R | (wire r (route P t r x)).val < lo} = padRows P lo t x (hA := hA) := by
  simp only [pad_iff P lo t x (Nat.lt_of_succ_le hA)]
  exact card_val_lt _ ((padRows_bounds P lo t x _).2.trans hA)

/-- The padding follows the same rule as the zeros. -/
theorem padRows_succ (P : ℕ → Fin R → Equiv.Perm (Fin N)) (lo t : ℕ) (w : Fin N)
    (hA : lo / N + 1 ≤ R) :
    padRows P lo (t + 1) w (hA := hA) =
      #{r : Fin R | r.val < padRows P lo t (P t r w) (hA := hA)} := by
  rw [← padRows_eq_card P lo (t + 1) w hA]
  simp only [route_succ, pad_iff P lo t _ (Nat.lt_of_succ_le hA)]

theorem sum_padRows (P : ℕ → Fin R → Equiv.Perm (Fin N)) (lo t : ℕ) (hA : lo / N + 1 ≤ R)
    (hlo : lo ≤ R * N) : ∑ w : Fin N, padRows P lo t w (hA := hA) = lo := by
  simp only [← padRows_eq_card P lo t _ hA]
  rw [← card_wire (route P t) (fun x ↦ x.val < lo)]
  exact card_val_lt lo hlo

/-! **Padding at the End** -/

theorem wire_rev_val (r : Fin R) (u : Fin N) :
    (wire (Fin.rev r) (Fin.rev u)).val = R * N - 1 - (wire r u).val := by
  rw [wire_val, wire_val, Fin.val_rev, Fin.val_rev]
  have hu := u.isLt
  have hr := r.isLt
  have := Nat.mul_le_mul_left N (show r.val + 1 ≤ R by omega)
  rw [Nat.mul_add_one] at this
  have e : N * (R - (r.val + 1)) = N * R - N * r.val - N := by
    rw [Nat.mul_sub, Nat.mul_add_one, Nat.sub_add_eq]
  rw [e, Nat.mul_comm R N]
  omega

/-- The wires from `R * N - s` on, in terms of rows counted from the bottom. -/
theorem wire_ge_iff (r : Fin R) (u : Fin N) (s : ℕ) (hs : s ≤ R * N) :
    R * N - s ≤ (wire r u).val ↔
      (Fin.rev r).val < s / N ∨ ((Fin.rev r).val = s / N ∧ (Fin.rev u).val < s % N) := by
  rw [← wire_lt_iff, wire_rev_val]
  have := (wire r u).isLt
  omega

/-- The number of padding rows at the bottom of block `x` in round `t`. -/
def padRowsEnd (P : ℕ → Fin R → Equiv.Perm (Fin N)) (s t : ℕ) (x : Fin N) (hA : s / N < R) : ℕ :=
  if (Fin.rev (route P t (Fin.rev ⟨s / N, hA⟩) x)).val < s % N then s / N + 1 else s / N

theorem padRowsEnd_bounds (P : ℕ → Fin R → Equiv.Perm (Fin N)) (s t : ℕ) (x : Fin N)
    (hA : s / N < R) :
    s / N ≤ padRowsEnd P s t x (hA := hA) ∧ padRowsEnd P s t x (hA := hA) ≤ s / N + 1 := by
  unfold padRowsEnd
  split_ifs <;> omega

/-- Block `x` holds end padding exactly in its bottom `padRowsEnd` rows. -/
theorem padEnd_iff (P : ℕ → Fin R → Equiv.Perm (Fin N)) (s t : ℕ) (x : Fin N) (hA : s / N < R)
    (hs : s ≤ R * N) (r : Fin R) :
    R * N - s ≤ (wire r (route P t r x)).val ↔ R - padRowsEnd P s t x (hA := hA) ≤ r.val := by
  rw [wire_ge_iff r _ s hs, Fin.val_rev]
  have hr := r.isLt
  have hr0 : (Fin.rev (⟨s / N, hA⟩ : Fin R)).val = R - (s / N + 1) := Fin.val_rev _
  unfold padRowsEnd
  constructor
  · rintro (a | ⟨a, b⟩)
    · split_ifs <;> omega
    · have e : r = Fin.rev ⟨s / N, hA⟩ := Fin.ext (by omega)
      subst e
      rw [ite_eq_left b]
      omega
  · intro a
    by_cases c : (Fin.rev (route P t (Fin.rev ⟨s / N, hA⟩) x)).val < s % N
    · rw [ite_eq_left c] at a
      rcases Nat.lt_or_ge (R - (r.val + 1)) (s / N) with b | b
      · exact .inl b
      · have e : r = Fin.rev ⟨s / N, hA⟩ := Fin.ext (by omega)
        subst e
        exact .inr ⟨by omega, c⟩
    · rw [ite_eq_right c] at a
      exact .inl (by omega)

theorem card_ge_sub {R : ℕ} (a : ℕ) (ha : a ≤ R) : #{r : Fin R | R - a ≤ r.val} = a := by
  rw [← card_map Fin.valEmbedding]
  refine (congrArg card ?_).trans (Nat.card_Ico (R - a) R |>.trans (by omega))
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  exact ⟨by rintro ⟨r, hr, rfl⟩; exact ⟨hr, r.isLt⟩, fun hx ↦ ⟨⟨x, hx.2⟩, hx.1, rfl⟩⟩

theorem padRowsEnd_eq_card (P : ℕ → Fin R → Equiv.Perm (Fin N)) (s t : ℕ) (x : Fin N)
    (hA : s / N + 1 ≤ R) (hs : s ≤ R * N) :
    #{r : Fin R | R * N - s ≤ (wire r (route P t r x)).val} = padRowsEnd P s t x (hA := hA) := by
  simp only [padEnd_iff P s t x (Nat.lt_of_succ_le hA) hs]
  exact card_ge_sub _ ((padRowsEnd_bounds P s t x _).2.trans hA)

theorem padRowsEnd_succ (P : ℕ → Fin R → Equiv.Perm (Fin N)) (s t : ℕ) (w : Fin N)
    (hA : s / N + 1 ≤ R) (hs : s ≤ R * N) :
    padRowsEnd P s (t + 1) w (hA := hA) =
      #{r : Fin R | R - padRowsEnd P s t (P t r w) (hA := hA) ≤ r.val} := by
  rw [← padRowsEnd_eq_card P s (t + 1) w hA hs]
  simp only [route_succ, padEnd_iff P s t _ (Nat.lt_of_succ_le hA) hs]

theorem sum_padRowsEnd (P : ℕ → Fin R → Equiv.Perm (Fin N)) (s t : ℕ) (hA : s / N + 1 ≤ R)
    (hs : s ≤ R * N) : ∑ w : Fin N, padRowsEnd P s t w (hA := hA) = s := by
  simp only [← padRowsEnd_eq_card P s t _ hA hs]
  rw [← card_wire (route P t) (fun x ↦ R * N - s ≤ x.val)]
  rw [← card_map Fin.valEmbedding]
  refine (congrArg card ?_).trans (Nat.card_Ico (R * N - s) (R * N) |>.trans (by omega))
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  exact ⟨by rintro ⟨r, hr, rfl⟩; exact ⟨hr, r.isLt⟩, fun hx ↦ ⟨⟨x, hx.2⟩, hx.1, rfl⟩⟩

/-- Counting rows from the bottom is counting rows from the top, reversed. -/
theorem card_rev {R : ℕ} (y : Fin R → ℕ) (hy : ∀ r, y r ≤ R) :
    #{r : Fin R | R - y r ≤ r.val} = #{r : Fin R | r.val < y (Fin.rev r)} := by
  refine card_equiv Fin.revPerm fun r ↦ ?_
  simp only [mem_filter, mem_univ, true_and, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  have := hy r
  have := r.isLt
  omega

end
