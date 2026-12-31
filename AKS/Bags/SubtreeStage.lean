module
/-
  # Subtrees Across One Stage

  `subregs pl b` (`AKS/Bags/Network.lean`) is the set of registers in bag `b` and all its
  descendants. One stage moves each register one level at most, so the subtree of `b` after the
  stage is the old one, minus what `b` sends up, plus what `b` gets from above
  (`mem_subregs_stageRegs`).

  Also: a bag's own registers are its subtree minus its children's subtrees (`mem_regs_iff`),
  and the placement after `t + 1` stages is `stageRegs` of the splits of stage `t`
  (`stages_succ_regs`). Some of these facts exist in `AKS/Bags/Depth.lean` and
  `AKS/Bags/Subtree.lean`, which import far more; this file needs only `Network.lean`.
-/

public import AKS.Bags.Network

@[expose] public section

open Finset

namespace SubtreeStage

variable {k : ℕ}

/-- What bag `b` gets from above in a stage: its parent's piece, or the root's own fringe. -/
def fromParent (splitOf : Bag k → BagSplit k) (b : Bag k) : Finset (Fin (2 ^ k)) :=
  if b.l = 0 then (splitOf b).toParent
  else if b.x % 2 = 0 then (splitOf b.parent).toLeft
  else (splitOf b.parent).toRight

theorem stageRegs_eq (splitOf : Bag k → BagSplit k) (b : Bag k) :
    stageRegs splitOf b = (if h : b.l < k then
      (splitOf (b.left h)).toParent ∪ (splitOf (b.right h)).toParent else ∅) ∪
      fromParent splitOf b := rfl

theorem fromParent_left (splitOf : Bag k → BagSplit k) (b : Bag k) (h : b.l < k) :
    fromParent splitOf (b.left h) = (splitOf b).toLeft := by
  simp only [fromParent, show ¬((b.left h).l = 0) from by show ¬(b.l + 1 = 0); omega, ite_false,
    Bag.left_x_mod b h, ite_true, Bag.left_parent_eq]

theorem fromParent_right (splitOf : Bag k → BagSplit k) (b : Bag k) (h : b.l < k) :
    fromParent splitOf (b.right h) = (splitOf b).toRight := by
  simp only [fromParent, show ¬((b.right h).l = 0) from by show ¬(b.l + 1 = 0); omega, ite_false,
    Bag.right_x_mod b h, Bag.right_parent_eq]

theorem subregs_eq (pl : Placement k) (b : Bag k) :
    subregs pl b = if h : b.l < k then
      pl.regs b ∪ subregs pl (b.left h) ∪ subregs pl (b.right h) else pl.regs b := by
  rw [subregs]

theorem mem_subregs_iff (pl : Placement k) (b : Bag k) (w : Fin (2 ^ k)) :
    w ∈ subregs pl b ↔ w ∈ pl.regs b ∨
      ∃ h : b.l < k, w ∈ subregs pl (b.left h) ∨ w ∈ subregs pl (b.right h) := by
  rw [subregs_eq]
  by_cases h : b.l < k
  · simp only [h, dite_true, mem_union, exists_true_left, or_assoc]
  · simp only [h, dite_false]
    exact ⟨.inl, fun h' ↦ h'.elim id fun ⟨h'', _⟩ ↦ h''.elim⟩

theorem regs_subset_subregs (pl : Placement k) (b : Bag k) : pl.regs b ⊆ subregs pl b :=
  fun _ hw ↦ (mem_subregs_iff pl b _).mpr (.inl hw)

/-- A register in a subtree belongs to a bag at least as deep as the subtree's root. -/
theorem exists_of_mem_subregs (pl : Placement k) :
    ∀ d (b : Bag k), k - b.l = d → ∀ w, w ∈ subregs pl b → ∃ c : Bag k, b.l ≤ c.l ∧ w ∈ pl.regs c
  | d, b, hd, w, hw => by
    rcases (mem_subregs_iff pl b w).mp hw with h | ⟨h, h'⟩
    · exact ⟨b, le_rfl, h⟩
    · have key : ∀ c : Bag k, c.l = b.l + 1 → w ∈ subregs pl c →
          ∃ c' : Bag k, b.l ≤ c'.l ∧ w ∈ pl.regs c' := fun c hc hw' ↦ by
        obtain ⟨c', h1, h2⟩ := exists_of_mem_subregs pl (k - c.l) c rfl w hw'
        exact ⟨c', by omega, h2⟩
      rcases h' with h' | h'
      · exact key _ rfl h'
      · exact key _ rfl h'
  termination_by d => d
  decreasing_by have := c.hl; omega

theorem disjoint_regs_subregs (pl : Placement k) (b c : Bag k) (hc : b.l < c.l) :
    Disjoint (pl.regs b) (subregs pl c) := by
  rw [disjoint_left]
  intro w hb hcw
  obtain ⟨d, hd, hdw⟩ := exists_of_mem_subregs pl _ c rfl w hcw
  exact disjoint_left.mp (pl.disjoint b d (fun e ↦ by rw [e] at hc; omega)) hb hdw

/-- A bag's own registers: its subtree minus its children's subtrees. -/
theorem mem_regs_iff (pl : Placement k) (b : Bag k) (w : Fin (2 ^ k)) :
    w ∈ pl.regs b ↔ w ∈ subregs pl b ∧
      ∀ h : b.l < k, w ∉ subregs pl (b.left h) ∧ w ∉ subregs pl (b.right h) := by
  constructor
  · intro hw
    refine ⟨regs_subset_subregs pl b hw, fun h ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩⟩
    · exact disjoint_left.mp (disjoint_regs_subregs pl b _ (by show b.l < b.l + 1; omega)) hw h'
    · exact disjoint_left.mp (disjoint_regs_subregs pl b _ (by show b.l < b.l + 1; omega)) hw h'
  · rintro ⟨hw, hn⟩
    rcases (mem_subregs_iff pl b w).mp hw with h | ⟨h, h'⟩
    · exact h
    · rcases h' with h' | h'
      · exact absurd h' (hn h).1
      · exact absurd h' (hn h).2

/-! **One stage** -/

section stage

variable (pl pl' : Placement k) (fr : Bag k → ℕ)
  (hregs : ∀ b, pl'.regs b = stageRegs (fun c ↦ split (pl.regs c) (fr c)) b)
  (hleaf : ∀ c : Bag k, ¬c.l < k → (pl.regs c).card / 2 ≤ fr c)
include hregs hleaf

/-- **Subtrees across a stage.** After the stage, the subtree of `b` holds the old one minus
    `b`'s own fringe, plus what `b` gets from above. -/
theorem mem_subregs_stageRegs :
    ∀ d (b : Bag k), k - b.l = d → ∀ w, w ∈ subregs pl' b ↔
      (w ∈ subregs pl b ∧ w ∉ (split (pl.regs b) (fr b)).toParent) ∨
        w ∈ fromParent (fun c ↦ split (pl.regs c) (fr c)) b
  | d, b, hd, w => by
    have hcov (c : Bag k) (hw : w ∈ pl.regs c) :
        w ∈ (split (pl.regs c) (fr c)).toParent ∨ w ∈ (split (pl.regs c) (fr c)).toLeft ∨
          w ∈ (split (pl.regs c) (fr c)).toRight :=
      split_covers _ _ hw
    by_cases h : b.l < k
    · have ihL := mem_subregs_stageRegs (k - (b.l + 1)) (b.left h) rfl w
      have ihR := mem_subregs_stageRegs (k - (b.l + 1)) (b.right h) rfl w
      rw [fromParent_left] at ihL
      rw [fromParent_right] at ihR
      have hsub := mem_subregs_iff pl b w
      have hsub' := mem_subregs_iff pl' b w
      simp only [h, exists_true_left] at hsub hsub'
      rw [hregs, stageRegs_eq, dite_eq_left_of_eq_true (eq_true h)] at hsub'
      simp only [mem_union] at hsub'
      have dL : w ∈ subregs pl (b.left h) → w ∉ pl.regs b := fun h1 h2 ↦
        disjoint_left.mp (disjoint_regs_subregs pl b _ (by show b.l < b.l + 1; omega)) h2 h1
      have dR : w ∈ subregs pl (b.right h) → w ∉ pl.regs b := fun h1 h2 ↦
        disjoint_left.mp (disjoint_regs_subregs pl b _ (by show b.l < b.l + 1; omega)) h2 h1
      have pL : w ∈ (split (pl.regs (b.left h)) (fr (b.left h))).toParent →
          w ∈ subregs pl (b.left h) :=
        fun h1 ↦ regs_subset_subregs _ _ (split_toParent_subset _ _ h1)
      have pR : w ∈ (split (pl.regs (b.right h)) (fr (b.right h))).toParent →
          w ∈ subregs pl (b.right h) :=
        fun h1 ↦ regs_subset_subregs _ _ (split_toParent_subset _ _ h1)
      have pb : w ∈ (split (pl.regs b) (fr b)).toParent → w ∈ pl.regs b :=
        fun h1 ↦ split_toParent_subset _ _ h1
      have lb : w ∈ (split (pl.regs b) (fr b)).toLeft → w ∈ pl.regs b :=
        fun h1 ↦ split_toLeft_subset _ _ h1
      have rb : w ∈ (split (pl.regs b) (fr b)).toRight → w ∈ pl.regs b :=
        fun h1 ↦ split_toRight_subset _ _ h1
      have plb : w ∈ (split (pl.regs b) (fr b)).toLeft →
          w ∉ (split (pl.regs b) (fr b)).toParent :=
        fun h1 h2 ↦ disjoint_left.mp (split_toParent_toLeft_disjoint _ _) h2 h1
      have prb : w ∈ (split (pl.regs b) (fr b)).toRight →
          w ∉ (split (pl.regs b) (fr b)).toParent :=
        fun h1 h2 ↦ disjoint_left.mp (split_toParent_toRight_disjoint _ _) h2 h1
      have cb := hcov b
      rw [hsub', ihL, ihR, hsub]
      clear hcov hsub hsub' ihL ihR hregs hleaf
      generalize (w ∈ subregs pl (b.left h)) = A₁ at *
      generalize (w ∈ subregs pl (b.right h)) = A₂ at *
      generalize (w ∈ pl.regs b) = A₃ at *
      generalize (w ∈ (split (pl.regs (b.left h)) (fr (b.left h))).toParent) = A₄ at *
      generalize (w ∈ (split (pl.regs (b.right h)) (fr (b.right h))).toParent) = A₅ at *
      generalize (w ∈ (split (pl.regs b) (fr b)).toParent) = A₆ at *
      generalize (w ∈ (split (pl.regs b) (fr b)).toLeft) = A₇ at *
      generalize (w ∈ (split (pl.regs b) (fr b)).toRight) = A₈ at *
      generalize (w ∈ fromParent (fun c ↦ split (pl.regs c) (fr c)) b) = A₉ at *
      constructor
      · rintro (((h4 | h5) | h9) | ((⟨h1, -⟩ | h7) | (⟨h2, -⟩ | h8)))
        · exact .inl ⟨.inr (.inl (pL h4)), fun h6 ↦ dL (pL h4) (pb h6)⟩
        · exact .inl ⟨.inr (.inr (pR h5)), fun h6 ↦ dR (pR h5) (pb h6)⟩
        · exact .inr h9
        · exact .inl ⟨.inr (.inl h1), fun h6 ↦ dL h1 (pb h6)⟩
        · exact .inl ⟨.inl (lb h7), plb h7⟩
        · exact .inl ⟨.inr (.inr h2), fun h6 ↦ dR h2 (pb h6)⟩
        · exact .inl ⟨.inl (rb h8), prb h8⟩
      · rintro (⟨(h3 | h1 | h2), h6⟩ | h9)
        · rcases cb h3 with h6' | h7 | h8
          · exact absurd h6' h6
          · exact .inr (.inl (.inr h7))
          · exact .inr (.inr (.inr h8))
        · by_cases h4 : A₄
          · exact .inl (.inl (.inl h4))
          · exact .inr (.inl (.inl ⟨h1, h4⟩))
        · by_cases h5 : A₅
          · exact .inl (.inl (.inr h5))
          · exact .inr (.inr (.inl ⟨h2, h5⟩))
        · exact .inl (.inr h9)
    · have hsub := mem_subregs_iff pl b w
      have hsub' := mem_subregs_iff pl' b w
      simp only [h, IsEmpty.exists_iff, or_false] at hsub hsub'
      rw [hregs, stageRegs_eq, dite_eq_right_of_eq_false (eq_false h), empty_union] at hsub'
      have hl := split_leaf (pl.regs b) (fr b) (hleaf b h)
      have cb := hcov b
      simp only [hl.1, hl.2, notMem_empty, or_false] at cb
      rw [hsub', hsub]
      constructor
      · exact .inr
      · rintro (⟨h1, h2⟩ | h1)
        · exact absurd (cb h1) h2
        · exact h1
  termination_by d => d
  decreasing_by all_goals omega

end stage

/-- The placement after `t + 1` stages: `stageRegs` of the splits of stage `t`. -/
theorem stages_succ_regs (p : Params) (k t : ℕ) (b : Bag k) :
    (stages p k (t + 1)).value.regs b =
      stageRegs (fun c ↦ split ((stages p k t).value.regs c)
        (fringe p k t c.l ((stages p k t).value.regs c).card)) b := by
  show (do let pl ← stages p k t; stage p pl t).value.regs b = _
  simp only [Build.value_bind]
  show (stage p (stages p k t).value t).value.regs b = _
  unfold stage separateAndSplit separate
  simp only [Build.value_bind, Build.value_pure]

end SubtreeStage

end
