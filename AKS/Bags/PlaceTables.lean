module
/-
  # Bag Placement Tables (integer form)

  The numbers that locate a bag's registers inside its subtree's interval (`docs/bag-placement.md`).
  After each stage the registers of a bag's whole subtree form one interval, the left child's
  subtree before the right one's, so a bag with nonempty child subtrees owns `below` registers
  under its left child's subtree, `mid` between the two and `above` over the right one's.
  `below` and `mid` follow a recurrence over the stages; this file states it over `ℤ`, with no
  truncation, so that the no-clamp conditions (`NoClamp`) are plain inequalities.
  `AKS/Bags/PlaceNoClamp.lean` proves them; `Uniform.BagPlace` has the same recurrence over `ℕ`.

  Key definitions, at stage `t`, level `l`, horizontal index `x`:
  - `fr`, `half`, `top`: a bag's split, `s = fr + 2 half + top` (`top` over `ℤ`)
  - `mid t l`, `below t l x`, `above t l x`: the three own intervals by the recurrence
  - `piece t l y b`: of the piece bag `(l, y)` hands child `b`, the part under that child's subtree
  - `HasKids t l`: some level below `l` is nonempty at stage `t`
  - `NoClamp t l x`: `fr ≤ below ≤ fr + half` and `top ≤ above ≤ top + half`

  Table facts: `bagCard_succ_succ`, `bagCard_succ_zero`, `bagCard_level_k`, `HasKids.parent`,
  `HasKids.child`, `HasKids.level_le`.
-/

public import AKS.Bags.Sizes

@[expose] public section

namespace PlaceInv

variable (p : Params) (k : ℕ)

/-! **Tables** -/

/-- The fringe of level `l`'s split at stage `t`. -/
def fr (t l : ℕ) : ℕ := fringe p k t l (bagCard p k t l)

/-- The size of each child's piece in level `l`'s split at stage `t`. -/
def half (t l : ℕ) : ℕ := bagCard p k t l / 2 - fr p k t l

/-- The registers above the middle that go to the parent, `fr + s % 2` when `fr ≤ s / 2`. -/
def top (t l : ℕ) : ℤ := bagCard p k t l - fr p k t l - 2 * half p k t l

/-- Own registers between the two child subtrees: the old children's top and bottom fringes. -/
def mid : ℕ → ℕ → ℤ
  | 0, _ => 0
  | t + 1, l => top p k t (l + 1) + fr p k t (l + 1)

/-- Own registers below the left child's subtree, by the recurrence: the part of the parent's
    piece under the old subtree, plus the old left child's bottom fringe. -/
def below : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | t + 1, 0, _ => fr p k t 1
  | t + 1, l + 1, x => below t l (x / 2) + (if x % 2 = 1 then mid p k t l - half p k t l else 0)
      - fr p k t l + fr p k t (l + 2)

/-- Own registers above the right child's subtree. -/
def above (t l x : ℕ) : ℤ := bagCard p k t l - below p k t l x - mid p k t l

/-- Of the piece that bag `(l, y)` hands its child `b` at stage `t`, the registers that lie below
    that child's subtree. -/
def piece (t l y b : ℕ) : ℤ :=
  below p k t l y + (if b = 1 then mid p k t l - half p k t l else 0) - fr p k t l

/-- Some level below `l` is nonempty at stage `t`: the child subtrees of every bag at level `l`
    are nonempty (sizes depend only on the level, `bagCard_eq_card`). -/
def HasKids (t l : ℕ) : Prop := ∃ j, l < j ∧ 0 < bagCard p k t j

/-- The split of bag `(l, x)` at stage `t` cuts where the recurrence assumes: the bottom fringe
    and the left piece straddle the left child's subtree's lower end, and the top fringe and the
    right piece the right child's subtree's upper end. -/
def NoClamp (t l x : ℕ) : Prop :=
  (fr p k t l : ℤ) ≤ below p k t l x ∧ below p k t l x ≤ fr p k t l + half p k t l ∧
    top p k t l ≤ above p k t l x ∧ above p k t l x ≤ top p k t l + half p k t l

variable {p k}

theorem below_succ_succ (t l x : ℕ) :
    below p k (t + 1) (l + 1) x = piece p k t l (x / 2) (x % 2) + fr p k t (l + 2) := by
  rfl

/-- No clamping at bag `(l, y)` puts both its pieces' lower parts in `[0, half]`. -/
theorem NoClamp.piece_bounds {t l y : ℕ} (h : NoClamp p k t l y) (b : ℕ) :
    0 ≤ piece p k t l y b ∧ piece p k t l y b ≤ half p k t l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold above top at h3 h4
  unfold piece
  by_cases hb : b = 1
  · rw [ite_eq_left hb]; omega
  · rw [ite_eq_right hb]; omega

/-! **Size recurrence in these terms** -/

theorem bagCard_succ_succ (t l : ℕ) (hl : l + 2 ≤ k) :
    bagCard p k (t + 1) (l + 1) =
      half p k t l + 2 * splitParentCard (bagCard p k t (l + 2)) (fr p k t (l + 2)) := by
  show rebagCard k (bagCard p k t) (fun l' ↦ fringe p k t l' (bagCard p k t l')) (l + 1) = _
  simp only [rebagCard, show l + 1 + 1 ≤ k from by omega, ite_true,
    show ¬(l + 1 = 0) from by omega, ite_false, Nat.add_sub_cancel, splitChildCard, half, fr,
    show l + 1 + 1 = l + 2 from rfl]
  omega

theorem bagCard_succ_zero (t : ℕ) (hk : 1 ≤ k) :
    bagCard p k (t + 1) 0 = 2 * splitParentCard (bagCard p k t 1) (fr p k t 1) := by
  show rebagCard k (bagCard p k t) (fun l' ↦ fringe p k t l' (bagCard p k t l')) 0 = _
  have he := bagCard_root_even p k hk t
  simp only [rebagCard, show 0 + 1 ≤ k from by omega, ite_true, fringe, splitParentCard_zero,
    fr, Nat.zero_add]
  omega

/-- Level `k` is empty after stage 0: level `k − 1` sends everything up. -/
theorem bagCard_level_k (t : ℕ) (hk : 2 ≤ k) : bagCard p k (t + 1) k = 0 := by
  show rebagCard k (bagCard p k t) (fun l' ↦ fringe p k t l' (bagCard p k t l')) k = _
  simp only [rebagCard, show ¬(k + 1 ≤ k) from by omega, ite_false,
    show ¬(k = 0) from by omega, splitChildCard, fringe, show ¬(k - 1 = 0) from by omega,
    show k ≤ k - 1 + 1 from by omega, ite_true]
  omega

/-- A nonempty bag below the root at stage `t + 1` got registers from a nonempty level-`j + 1`
    bag or a nonzero piece from level `j − 1`. -/
theorem pos_of_succ {t j : ℕ} (hj : 1 ≤ j) (h : 0 < bagCard p k (t + 1) j) :
    0 < bagCard p k t (j + 1) ∨ 0 < half p k t (j - 1) := by
  change 0 < rebagCard k (bagCard p k t) (fun l' ↦ fringe p k t l' (bagCard p k t l')) j at h
  simp only [rebagCard, show ¬(j = 0) from by omega, ite_false, splitChildCard,
    splitParentCard] at h
  simp only [half, fr]
  split at h <;> omega

theorem bagCard_zero_pos {j : ℕ} (hj : 1 ≤ j) : bagCard p k 0 j = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rfl

/-! **Bags with nonempty child subtrees** -/

theorem HasKids.pos {t l : ℕ} (h : HasKids p k t l) : 1 ≤ t := by
  obtain ⟨j, hj, hpos⟩ := h
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [bagCard_zero_pos (by omega)] at hpos; omega
  · exact ht

theorem HasKids.parent {t l : ℕ} (h : HasKids p k (t + 1) (l + 1)) : HasKids p k t l := by
  obtain ⟨j, hj, hpos⟩ := h
  rcases pos_of_succ (by omega) hpos with h1 | h1
  · exact ⟨j + 1, by omega, h1⟩
  · exact ⟨j - 1, by omega, by simp only [half] at h1; omega⟩

/-- An active bag (`t + l` even) with nonempty child subtrees at stage `t + 1`: its old children
    had nonempty child subtrees too, or handed down a nonempty piece. -/
theorem HasKids.child {t l : ℕ} (hk : 1 ≤ k) (hpar : (t + 1 + l) % 2 = 0)
    (h : HasKids p k (t + 1) l) : HasKids p k t (l + 1) ∨ 0 < half p k t (l + 1) := by
  obtain ⟨j, hj, hpos⟩ := h
  rcases pos_of_succ (by omega) hpos with h1 | h1
  · exact .inl ⟨j + 1, by omega, h1⟩
  · rcases Nat.lt_or_ge (l + 1) (j - 1) with h2 | h2
    · exact .inl ⟨j - 1, h2, by simp only [half] at h1; omega⟩
    · rcases Nat.lt_or_ge (j - 1) (l + 1) with h3 | h3
      · have h0 : bagCard p k t l = 0 := bagCard_odd_eq_zero p k hk t l (by omega)
        simp only [half, show j - 1 = l from by omega, h0] at h1; omega
      · exact .inr (by rwa [show j - 1 = l + 1 from by omega] at h1)

/-- Active bags with nonempty child subtrees sit at least three levels above the leaves: level
    `k` is empty and level `l + 1` has the wrong parity. -/
theorem HasKids.level_le {t l : ℕ} (hk : 2 ≤ k) (hpar : (t + l) % 2 = 0)
    (h : HasKids p k t l) : l + 3 ≤ k := by
  have ht := h.pos
  obtain ⟨j, hj, hpos⟩ := h
  have hjk : j ≤ k := by
    by_contra hc; rw [bagCard_above_k p k t j (by omega)] at hpos; omega
  have hjk' : j ≠ k := by
    rintro rfl
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [bagCard_level_k t hk] at hpos; omega
  have hj1 : j ≠ l + 1 := by
    rintro rfl
    rw [bagCard_odd_eq_zero p k (by omega) t (l + 1) (by omega)] at hpos; omega
  omega

end PlaceInv
