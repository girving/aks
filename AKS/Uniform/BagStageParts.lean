module
/-
  # One Stage of the Bag Tree as a Union of Parts

  The comparators of stage `t` of the bag tree at `seiferasParams` (`AKS/Bags/Network.lean`:
  `stage`) are the separators of all bags, each scatter-embedded on the first `2 ⌊s / 2⌋` of its
  bag's `s` registers in sorted order (`separate`; with `s` odd the top register sits out).

  Here the bags are the parts of a `Parts` (`Union.lean`): part `j` is the bag `(l, x)` with
  `j + 1 = 2^l + x` (`bagOf`, `bagIdx`), so the `2^(k + 1) − 1` bags are the parts `j < 2^(k+1) − 1`;
  part `j`'s wires are the first `2 ⌊s / 2⌋` registers of its bag after `t` stages, embedded as
  in `separate` (`sepEmb`), and `locate` finds a wire's bag and its rank among the bag's
  registers (`rank`). The laws of `Parts` hold unconditionally (`stageParts`).
-/

public import AKS.Uniform.Union
public import AKS.Bags.Network

@[expose] public section

namespace Uniform

namespace BagStage

open Finset

/-! **Ranks in a finite set** -/

/-- The number of elements of `s` below `w`. -/
def rank {n : ℕ} (s : Finset (Fin n)) (w : Fin n) : ℕ := (s.filter (· < w)).card

theorem rank_orderEmbOfFin {n : ℕ} (s : Finset (Fin n)) (a : Fin s.card) :
    rank s (s.orderEmbOfFin rfl a) = a.val := by
  set f := s.orderEmbOfFin rfl
  have e : s.filter (· < f a) = (univ.filter (· < a)).image f := by
    ext w
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hw, hlt⟩
      obtain ⟨i, rfl⟩ : w ∈ Set.range f := by rw [range_orderEmbOfFin]; exact hw
      exact ⟨i, f.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨orderEmbOfFin_mem s rfl i, f.lt_iff_lt.mpr hi⟩
  unfold rank
  rw [e, card_image_of_injective _ f.injective, filter_gt_eq_Iio, Fin.card_Iio]

theorem rank_lt {n : ℕ} {s : Finset (Fin n)} {w : Fin n} (hw : w ∈ s) : rank s w < s.card := by
  unfold rank
  exact card_lt_card (filter_ssubset.mpr ⟨w, hw, lt_irrefl _⟩)

theorem orderEmbOfFin_rank {n : ℕ} {s : Finset (Fin n)} {w : Fin n} (hw : w ∈ s) :
    s.orderEmbOfFin rfl ⟨rank s w, rank_lt hw⟩ = w := by
  have hm : w ∈ Set.range (s.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hw
  obtain ⟨i, rfl⟩ := hm
  congr 1
  exact Fin.ext (rank_orderEmbOfFin s i)

/-- The embedding of `separate`: the first `2 ⌊s / 2⌋` elements of `s`, in order. -/
def sepEmb {n : ℕ} (s : Finset (Fin n)) : Fin (2 * (s.card / 2)) ↪o Fin n :=
  (Fin.castLEOrderEmb (by omega : 2 * (s.card / 2) ≤ s.card)).trans (s.orderEmbOfFin rfl)

theorem rank_sepEmb {n : ℕ} (s : Finset (Fin n)) (a : Fin (2 * (s.card / 2))) :
    rank s (sepEmb s a) = a.val :=
  rank_orderEmbOfFin s _

theorem sepEmb_mem {n : ℕ} (s : Finset (Fin n)) (a : Fin (2 * (s.card / 2))) : sepEmb s a ∈ s :=
  orderEmbOfFin_mem s rfl _

/-! **Bags as numbered parts** -/

/-- The number of bags, `2^(k + 1) − 1`. -/
def count (k : ℕ) : ℕ := 2 ^ (k + 1) - 1

/-- The level of part `j`: `j + 1 = 2^l + x`. -/
def lvlOf (j : ℕ) : ℕ := (j + 1).size - 1

/-- The index of part `j` within its level. -/
def idxOf (j : ℕ) : ℕ := j + 1 - 2 ^ lvlOf j

theorem pow_lvlOf_le (j : ℕ) : 2 ^ lvlOf j ≤ j + 1 := by
  have h := Nat.lt_size.mpr (show 2 ^ 0 ≤ j + 1 by simp)
  exact Nat.lt_size.mp (show lvlOf j < (j + 1).size by unfold lvlOf; omega)

theorem lt_pow_lvlOf (j : ℕ) : j + 1 < 2 ^ (lvlOf j + 1) := by
  have h := Nat.lt_size.mpr (show 2 ^ 0 ≤ j + 1 by simp)
  exact Nat.size_le.mp (show (j + 1).size ≤ lvlOf j + 1 by unfold lvlOf; omega)

theorem idxOf_lt (j : ℕ) : idxOf j < 2 ^ lvlOf j := by
  have h1 := pow_lvlOf_le j
  have h2 := lt_pow_lvlOf j
  rw [pow_succ] at h2
  unfold idxOf; omega

theorem lt_count_iff {k j : ℕ} : j < count k ↔ (j + 1).size ≤ k + 1 := by
  rw [Nat.size_le]; unfold count
  have := Nat.one_le_two_pow (n := k + 1)
  omega

theorem lvlOf_le {k j : ℕ} (h : j < count k) : lvlOf j ≤ k := by
  have := lt_count_iff.mp h
  unfold lvlOf; omega

/-- Part `j`'s bag (the root for `j` past the last bag). -/
def bagOf (k j : ℕ) : Bag k :=
  if h : j < count k then ⟨lvlOf j, idxOf j, lvlOf_le h, idxOf_lt j⟩ else Bag.root k

/-- The part of bag `b`. -/
def bagIdx {k : ℕ} (b : Bag k) : ℕ := 2 ^ b.l + b.x - 1

theorem size_bag {l x : ℕ} (hx : x < 2 ^ l) : (2 ^ l + x).size = l + 1 := by
  apply le_antisymm
  · rw [Nat.size_le, pow_succ]; omega
  · exact Nat.lt_size.mpr (Nat.le_add_right _ _)

theorem bagIdx_succ {k : ℕ} (b : Bag k) : bagIdx b + 1 = 2 ^ b.l + b.x := by
  have := Nat.one_le_two_pow (n := b.l)
  unfold bagIdx; omega

theorem bagIdx_lt {k : ℕ} (b : Bag k) : bagIdx b < count k := by
  rw [lt_count_iff, bagIdx_succ, size_bag b.hx]
  have := b.hl; omega

theorem lvlOf_bagIdx {k : ℕ} (b : Bag k) : lvlOf (bagIdx b) = b.l := by
  rw [lvlOf, bagIdx_succ, size_bag b.hx]; rfl

theorem bagOf_bagIdx {k : ℕ} (b : Bag k) : bagOf k (bagIdx b) = b := by
  rw [bagOf, dite_eq_left (bagIdx_lt b)]
  have hl := lvlOf_bagIdx b
  have hs := bagIdx_succ b
  refine Bag.ext hl ?_
  show bagIdx b + 1 - 2 ^ lvlOf (bagIdx b) = b.x
  rw [hl, hs]; omega

theorem bagOf_l {k j : ℕ} (h : j < count k) : (bagOf k j).l = lvlOf j := by
  rw [bagOf, dite_eq_left h]

theorem bagOf_x {k j : ℕ} (h : j < count k) : (bagOf k j).x = idxOf j := by
  rw [bagOf, dite_eq_left h]

theorem bagIdx_bagOf {k j : ℕ} (h : j < count k) : bagIdx (bagOf k j) = j := by
  have h1 := pow_lvlOf_le j
  have hs := bagIdx_succ (bagOf k j)
  rw [bagOf_l h, bagOf_x h] at hs
  unfold idxOf at hs; omega

/-! **The parts of stage `t`** -/

/-- The placement after `t` stages at `seiferasParams`. -/
abbrev pl (k t : ℕ) : Placement k := (stages seiferasParams k t).value

/-- Part `j`'s bag's registers after `t` stages. -/
def regsOf (k t j : ℕ) : Finset (Fin (2 ^ k)) := (pl k t).regs (bagOf k j)

/-- Half the size of part `j`'s bag: its separator runs on `2 · half` wires. -/
abbrev half (k t j : ℕ) : ℕ := (regsOf k t j).card / 2

theorem regsOf_disjoint {k t j j' : ℕ} (hj : j < count k) (hj' : j' < count k) {w : Fin (2 ^ k)}
    (h : w ∈ regsOf k t j) (h' : w ∈ regsOf k t j') : j = j' := by
  by_contra hne
  have hb : bagOf k j ≠ bagOf k j' := fun e ↦ hne (by
    rw [← bagIdx_bagOf hj, ← bagIdx_bagOf hj', e])
  exact disjoint_left.mp ((pl k t).disjoint _ _ hb) h h'

/-- Part `j`'s wire `w`, if `w` lies in a part: the first part holding `w` and `w`'s rank. -/
def locate (k t : ℕ) (w : Fin (2 ^ k)) : Option (Σ j, Fin (2 * half k t j)) :=
  match (List.range (count k)).find? (fun j ↦ decide (w ∈ regsOf k t j)) with
  | none => none
  | some j => if h : rank (regsOf k t j) w < 2 * half k t j then some ⟨j, ⟨_, h⟩⟩ else none

theorem find_eq {k t j : ℕ} (hj : j < count k) {w : Fin (2 ^ k)} (hw : w ∈ regsOf k t j) :
    (List.range (count k)).find? (fun j ↦ decide (w ∈ regsOf k t j)) = some j := by
  have hs : ((List.range (count k)).find? (fun j ↦ decide (w ∈ regsOf k t j))).isSome := by
    rw [List.find?_isSome]; exact ⟨j, List.mem_range.mpr hj, by simpa using hw⟩
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp hs
  have h1 := List.find?_some hj'
  have h2 := List.mem_range.mp (List.mem_of_find?_eq_some hj')
  rw [hj', regsOf_disjoint h2 hj (by simpa using h1) hw]

theorem locate_eq {k t j : ℕ} (hj : j < count k) {w : Fin (2 ^ k)} (hw : w ∈ regsOf k t j) :
    locate k t w =
      if h : rank (regsOf k t j) w < 2 * half k t j then some ⟨j, ⟨_, h⟩⟩ else none := by
  unfold locate; rw [find_eq hj hw]

/-- The bags of stage `t` as parts, each of `2 ⌊s / 2⌋` wires. -/
def stageParts (k t : ℕ) : Parts (2 ^ k) (fun j ↦ 2 * half k t j) where
  count := count k
  emb j := sepEmb (regsOf k t j)
  locate := locate k t
  locate_emb j a hj := by
    rw [locate_eq hj (sepEmb_mem _ a)]
    have h := rank_sepEmb (regsOf k t j) a
    rw [dite_eq_left (by rw [h]; exact a.isLt)]
    congr 2
    exact Fin.ext h
  emb_locate w j a h := by
    unfold locate at h
    cases hf : (List.range (count k)).find? (fun j ↦ decide (w ∈ regsOf k t j)) with
    | none => rw [hf] at h; simp at h
    | some j' =>
      rw [hf] at h
      have hj' := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hw : w ∈ regsOf k t j' := by simpa using List.find?_some hf
      simp only at h
      split_ifs at h with hr
      obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h)
      refine ⟨hj', ?_⟩
      rw [← eq_of_heq ha]
      exact orderEmbOfFin_rank hw

end BagStage

end Uniform

end
