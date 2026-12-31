module
/-
  # The Bag Placement Invariant

  `docs/bag-placement.md`: after every stage, the registers of each bag's subtree form an
  interval `[S b, S b + bagN t l)`, the left child's subtree starting `A` above `S b` and the
  right child's `A + bagN t (l + 1) + M` above, where `A`, `M` are what the descent of
  `placeSpec` uses (`aO`, `mO`: `bagA`, `bagM`, or `0` for an empty bag). `Inv t S` states this
  for a start function `S`; `inv_zero` is the start. `inN_regs_iff`: a bag's own registers are
  then the interval minus its children's subtrees (`SplitRank.Own`).

  Table facts for the induction: `bagN_succ` (subtree sizes across a stage),
  `act_facts` (`noClamp_spec_of_par` with `aO = bagA`, `mO = bagM`).
-/

public import AKS.Uniform.BagPlaceNoClamp
public import AKS.Bags.SplitRank
public import AKS.Bags.SubtreeStage

@[expose] public section

namespace Uniform

namespace BagPlace

open SplitRank SubtreeStage PlaceInv

variable (p : Params) (k : ℕ)

/-- Own registers below the left child's subtree, as the descent uses them. -/
def aO (t l x : ℕ) : ℕ := if bagCard p k t l = 0 then 0 else bagA p k t l x

/-- Own registers between the children's subtrees, as the descent uses them. -/
def mO (t l : ℕ) : ℕ := if bagCard p k t l = 0 then 0 else bagM p k t l

/-- The subtree of `b` after `t` stages is the interval `[S b, S b + bagN t b.l)`. -/
def SubIv (t : ℕ) (S : Bag k → ℕ) (b : Bag k) : Prop :=
  ∀ w, InN (subregs (stages p k t).value b) w ↔ S b ≤ w ∧ w < S b + bagN p k t b.l

/-- **The placement invariant** after `t` stages, with subtree starts `S`. -/
structure Inv (t : ℕ) (S : Bag k → ℕ) : Prop where
  root : S (Bag.root k) = 0
  all : ∀ w, w ∈ subregs (stages p k t).value (Bag.root k)
  sub : ∀ b, SubIv p k t S b
  left : ∀ b (h : b.l < k), bagN p k t (b.l + 1) ≠ 0 →
    S (b.left h) = S b + aO p k t b.l b.x
  right : ∀ b (h : b.l < k), bagN p k t (b.l + 1) ≠ 0 →
    S (b.right h) = S b + aO p k t b.l b.x + bagN p k t (b.l + 1) + mO p k t b.l

variable {p k}

/-! **Subtree sizes** -/

theorem bagN_eq_zero {t : ℕ} : ∀ d l, k + 1 - l = d → (∀ j, l ≤ j → bagCard p k t j = 0) →
    bagN p k t l = 0
  | 0, l, h, _ => bagN_of_lt p k (by omega)
  | d + 1, l, h, hz => by
    rw [bagN_of_le p k (by omega), hz l le_rfl,
      bagN_eq_zero d (l + 1) (by omega) (fun j hj ↦ hz j (by omega))]

theorem bagN_zero_pos {l : ℕ} (hl : 1 ≤ l) : bagN p k 0 l = 0 :=
  bagN_eq_zero _ l rfl (fun _ hj ↦ bagCard_zero_pos (by omega))

theorem bagN_zero_zero : bagN p k 0 0 = 2 ^ k := by
  rw [bagN_of_le p k (Nat.zero_le _), bagN_zero_pos le_rfl]; rfl

theorem card_eq_bagN {t l : ℕ} (hl : l ≤ k) :
    bagCard p k t l = bagN p k t l - 2 * bagN p k t (l + 1) := by
  rw [bagN_of_le p k hl]; omega

/-- Subtree sizes across a stage, below the root: the bag's own fringe leaves, its parent's
    piece arrives. -/
theorem bagN_succ (hk : 2 ≤ k) (t : ℕ) :
    ∀ d l, k - l = d → 1 ≤ l → l ≤ k →
      bagN p k (t + 1) l + splitParentCard (bagCard p k t l) (bagF p k t l) =
        bagN p k t l + bagH p k t (l - 1)
  | 0, l, hd, h1, hl => by
    rw [bagN_of_le p k hl, bagN_of_le p k hl, bagN_of_lt p k (by omega),
      bagN_of_lt p k (by omega)]
    have hc : bagCard p k (t + 1) l = 0 := by
      rw [show l = k by omega]; exact bagCard_level_k t hk
    have hf : bagF p k t l = bagCard p k t l / 2 := by
      simp only [bagF, fringe, show ¬(l = 0) from by omega, show k ≤ l + 1 from by omega,
        ite_false, ite_true]
    have hf' : bagF p k t (l - 1) = bagCard p k t (l - 1) / 2 := by
      simp only [bagF, fringe, show ¬(l - 1 = 0) from by omega, show k ≤ l - 1 + 1 from by omega,
        ite_false, ite_true]
    simp only [bagH, hc, hf, hf', splitParentCard]
    omega
  | d + 1, l, hd, h1, hl => by
    have ih := bagN_succ hk t d (l + 1) (by omega) (by omega) (by omega)
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have hc := bagCard_succ_succ (p := p) (k := k) t l' (by omega)
    rw [show l' + 2 = l' + 1 + 1 from rfl] at hc
    rw [bagN_of_le p k (by omega), bagN_of_le p k (by omega : l' + 1 ≤ k)]
    simp only [half, fr] at hc
    simp only [bagH, bagF, Nat.add_sub_cancel] at ih ⊢
    have := splitParentCard_add_two_childCard (bagCard p k t (l' + 1))
      (fringe p k t (l' + 1) (bagCard p k t (l' + 1)))
    simp only [splitChildCard] at this
    omega

theorem bagN_succ_zero (hk : 2 ≤ k) (t : ℕ) : bagN p k (t + 1) 0 = bagN p k t 0 := by
  have ih := bagN_succ (p := p) hk t (k - 1) 1 rfl le_rfl (by omega)
  have hc := bagCard_succ_zero (p := p) (k := k) t (by omega)
  rw [bagN_of_le p k (Nat.zero_le _), bagN_of_le p k (Nat.zero_le _)]
  have he := bagCard_root_even p k (by omega) t
  have hf0 : bagF p k t 0 = 0 := by simp only [bagF, fringe, ite_true]
  simp only [fr] at hc
  simp only [bagH, hf0, Nat.sub_self] at ih
  simp only [Nat.zero_add]
  have := splitParentCard_add_two_childCard (bagCard p k t 1)
    (fringe p k t 1 (bagCard p k t 1))
  simp only [splitChildCard, bagF] at this ih
  omega

/-! **No-clamp facts with the descent's `A` and `M`** -/

/-- At an active level with nonempty child subtrees: `noClamp_spec_of_par`, and the descent's
    `aO`, `mO` are `bagA`, `bagM` (both `0` for an empty bag). -/
theorem act_facts (hp : PlaceOK p) (hk : 10 ≤ k) {t l : ℕ} (ht : t ≤ numStages p k)
    (hpar : (t + l) % 2 = 0) (hN : bagN p k t (l + 1) ≠ 0) (x : ℕ) :
    aO p k t l x = bagA p k t l x ∧ mO p k t l = bagM p k t l ∧
      bagF p k t l ≤ bagA p k t l x ∧ bagA p k t l x ≤ bagCard p k t l / 2 ∧
      bagA p k t l x + bagM p k t l ≤ bagCard p k t l ∧
      bagCard p k t l - bagF p k t l - 2 * (bagCard p k t l / 2 - bagF p k t l) ≤
        bagCard p k t l - bagA p k t l x - bagM p k t l ∧
      bagCard p k t l - bagA p k t l x - bagM p k t l ≤ bagCard p k t l - bagCard p k t l / 2 := by
  have h := noClamp_spec_of_par hp hk ht hpar hN x
  simp only [bagTop, bagH] at h
  unfold aO mO
  generalize bagA p k t l x = A at *
  generalize bagM p k t l = M at *
  generalize bagF p k t l = F at *
  by_cases hc : bagCard p k t l = 0
  · simp only [hc, ite_true] at h ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · simp only [hc, ite_false]
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! **Own registers** -/

theorem inN_subregs_lt {pl : Placement k} {b : Bag k} {w : ℕ} (h : InN (subregs pl b) w) :
    w < 2 ^ k := h.1

/-- Under the invariant, a bag's own registers are its subtree's interval minus its children's
    subtrees. -/
theorem inN_regs_iff {t : ℕ} {S : Bag k → ℕ} (hI : Inv p k t S) (b : Bag k) (w : ℕ) :
    InN ((stages p k t).value.regs b) w ↔
      Own (S b) (aO p k t b.l b.x) (mO p k t b.l) (bagN p k t (b.l + 1)) (bagN p k t b.l) w := by
  have hreg (hw : w < 2 ^ k) := mem_regs_iff (stages p k t).value b ⟨w, hw⟩
  have hsub := hI.sub b w
  unfold Own
  by_cases hl : b.l < k
  · have hL := hI.sub (b.left hl) w
    have hR := hI.sub (b.right hl) w
    have hLl : (b.left hl).l = b.l + 1 := rfl
    have hRl : (b.right hl).l = b.l + 1 := rfl
    rw [hLl] at hL
    rw [hRl] at hR
    by_cases hN : bagN p k t (b.l + 1) = 0
    · rw [hN] at hL hR ⊢
      constructor
      · rintro ⟨hw, hm⟩
        have := (hsub.mp ⟨hw, ((hreg hw).mp hm).1⟩); omega
      · intro h
        obtain ⟨hw, hm⟩ := hsub.mpr ⟨h.1, h.2.1⟩
        exact ⟨hw, (hreg hw).mpr ⟨hm, fun _ ↦ ⟨fun h' ↦ by have := hL.mp ⟨hw, h'⟩; omega,
          fun h' ↦ by have := hR.mp ⟨hw, h'⟩; omega⟩⟩⟩
    · rw [hI.left b hl hN] at hL
      rw [hI.right b hl hN] at hR
      constructor
      · rintro ⟨hw, hm⟩
        obtain ⟨hm, hn⟩ := (hreg hw).mp hm
        have h1 := hsub.mp ⟨hw, hm⟩
        refine ⟨h1.1, h1.2, fun h' ↦ (hn hl).1 (hL.mpr (by omega)).2,
          fun h' ↦ (hn hl).2 (hR.mpr (by omega)).2⟩
      · rintro ⟨h1, h2, h3, h4⟩
        obtain ⟨hw, hm⟩ := hsub.mpr ⟨h1, h2⟩
        exact ⟨hw, (hreg hw).mpr ⟨hm, fun _ ↦ ⟨fun h' ↦ h3 (by have := hL.mp ⟨hw, h'⟩; omega),
          fun h' ↦ h4 (by have := hR.mp ⟨hw, h'⟩; omega)⟩⟩⟩
  · have hN : bagN p k t (b.l + 1) = 0 := bagN_of_lt p k (by omega)
    rw [hN]
    constructor
    · rintro ⟨hw, hm⟩
      have := hsub.mp ⟨hw, ((hreg hw).mp hm).1⟩; omega
    · intro h
      obtain ⟨hw, hm⟩ := hsub.mpr ⟨h.1, h.2.1⟩
      exact ⟨hw, (hreg hw).mpr ⟨hm, fun h' ↦ absurd h' hl⟩⟩

/-! **The start** -/

theorem stages_zero_value : (stages p k 0).value = start k := rfl

/-- The invariant before any stage: everything at the root, all starts `0`. -/
theorem inv_zero : Inv p k 0 (fun _ ↦ 0) where
  root := rfl
  all w := by
    rw [stages_zero_value]
    exact regs_subset_subregs _ _ (by simp [start, Bag.root])
  sub b w := by
    rw [stages_zero_value]
    by_cases hb : b.l = 0
    · have hx : b = Bag.root k := Bag.ext hb (by have := b.hx; rw [hb] at this; simp [Bag.root]; omega)
      subst hx
      rw [show (Bag.root k).l = 0 from rfl, bagN_zero_zero]
      exact ⟨fun h ↦ ⟨Nat.zero_le _, by simp only [Nat.zero_add]; exact h.1⟩, fun h ↦
        ⟨by simpa only [Nat.zero_add] using h.2,
          regs_subset_subregs _ _ (by simp [start, Bag.root])⟩⟩
    · rw [bagN_zero_pos (by omega)]
      refine ⟨fun ⟨hw, hm⟩ ↦ ?_, fun h ↦ by omega⟩
      obtain ⟨c, hc, hcw⟩ := exists_of_mem_subregs _ _ b rfl _ hm
      have : c.l = 0 ∧ c.x = 0 := by
        by_contra hn; simp only [start, hn, ite_false] at hcw; exact Finset.notMem_empty _ hcw
      omega
  left b h hN := absurd (bagN_zero_pos (by omega)) hN
  right b h hN := absurd (bagN_zero_pos (by omega)) hN

end BagPlace

end Uniform

end
