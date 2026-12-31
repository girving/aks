module
/-
  # Splits of Sets Given by an Enumeration

  `split` (`AKS/Bags/Network.lean`) hands out rank ranges of a register set's sorted order. When
  the set is described by an increasing enumeration `g` (its `r`-th smallest element is `g r`),
  each part is the image of a range of ranks under `g` (`Enum.inN_toLeft` etc.), and an element's
  rank is its preimage (`Enum.card_filter_lt`). Values are taken as natural numbers: `InN R w`
  says `w` is the value of an element of `R`.

  The sets that arise in the bag tree are a bag's own registers: an interval `[S, S + N)` with two
  holes `[S + a, S + a + L)` and `[S + a + L + m, S + a + 2L + m)`, the child subtrees (`Own`).
  `ownEnum` enumerates them and `ownRank` is the rank of an element; `Own.enum` packages this,
  so the parts of a split are rank conditions on `ownRank` (`Own.inN_toParent` etc.).
-/

public import AKS.Bags.Network

@[expose] public section

open Finset

namespace SplitRank

variable {k : ℕ}

/-- `w` is the value of an element of `R`. -/
def InN (R : Finset (Fin (2 ^ k))) (w : ℕ) : Prop := ∃ h : w < 2 ^ k, (⟨w, h⟩ : Fin (2 ^ k)) ∈ R

theorem inN_iff {R : Finset (Fin (2 ^ k))} (w : Fin (2 ^ k)) : InN R w ↔ w ∈ R :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨w.2, h⟩⟩

/-- `g` enumerates `R` in increasing order: `R` is the image of the ranks `[0, R.card)`. -/
structure Enum (R : Finset (Fin (2 ^ k))) (g : ℕ → ℕ) : Prop where
  mono : StrictMono g
  mem : ∀ w, InN R w ↔ ∃ r < R.card, g r = w

namespace Enum

variable {R : Finset (Fin (2 ^ k))} {g : ℕ → ℕ}

theorem lt (h : Enum R g) {r : ℕ} (hr : r < R.card) : g r < 2 ^ k :=
  ((h.mem (g r)).mpr ⟨r, hr, rfl⟩).1

theorem val_orderEmbOfFin (h : Enum R g) (j : Fin R.card) :
    ((R.orderEmbOfFin rfl j : Fin (2 ^ k)) : ℕ) = g j := by
  let f : Fin R.card → Fin (2 ^ k) := fun j ↦ ⟨g j, h.lt j.2⟩
  have hf : f = R.orderEmbOfFin rfl :=
    orderEmbOfFin_unique rfl (fun j ↦ ((h.mem (g j)).mpr ⟨j, j.2, rfl⟩).2)
      (fun _ _ hij ↦ h.mono hij)
  rw [← hf]

/-- An element of the image of a set of ranks is the image of one of them. -/
theorem inN_image (h : Enum R g) (P : Fin R.card → Prop) [DecidablePred P] (w : ℕ) :
    InN ((univ.filter P).image (R.orderEmbOfFin rfl)) w ↔
      ∃ r, ∃ hr : r < R.card, P ⟨r, hr⟩ ∧ g r = w := by
  constructor
  · rintro ⟨hw, hm⟩
    simp only [mem_image, mem_filter, mem_univ, true_and] at hm
    obtain ⟨j, hj, he⟩ := hm
    refine ⟨j, j.2, hj, ?_⟩
    rw [← h.val_orderEmbOfFin j, he]
  · rintro ⟨r, hr, hP, rfl⟩
    refine ⟨h.lt hr, ?_⟩
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨⟨r, hr⟩, hP, Fin.ext (h.val_orderEmbOfFin _)⟩

theorem inN_toParent (h : Enum R g) (f w : ℕ) :
    InN (split R f).toParent w ↔ ∃ r < R.card,
      (r < f ∨ f + 2 * (R.card / 2 - f) ≤ r) ∧ g r = w := by
  rw [split, h.inN_image]
  exact ⟨fun ⟨r, hr, h1, h2⟩ ↦ ⟨r, hr, h1, h2⟩, fun ⟨r, hr, h1, h2⟩ ↦ ⟨r, hr, h1, h2⟩⟩

theorem inN_toLeft (h : Enum R g) (f w : ℕ) :
    InN (split R f).toLeft w ↔ ∃ r < R.card,
      (f ≤ r ∧ r < f + (R.card / 2 - f)) ∧ g r = w := by
  rw [split, h.inN_image]
  exact ⟨fun ⟨r, hr, h1, h2⟩ ↦ ⟨r, hr, h1, h2⟩, fun ⟨r, hr, h1, h2⟩ ↦ ⟨r, hr, h1, h2⟩⟩

theorem inN_toRight (h : Enum R g) (f w : ℕ) :
    InN (split R f).toRight w ↔ ∃ r < R.card,
      (f + (R.card / 2 - f) ≤ r ∧ r < f + 2 * (R.card / 2 - f)) ∧ g r = w := by
  rw [split, h.inN_image]
  exact ⟨fun ⟨r, hr, h1, h2⟩ ↦ ⟨r, hr, h1, h2⟩, fun ⟨r, hr, h1, h2⟩ ↦ ⟨r, hr, h1, h2⟩⟩

/-- The rank of the `r`-th element: `r` elements of `R` lie below it. -/
theorem card_filter_lt (h : Enum R g) {r : ℕ} (hr : r < R.card) (w : Fin (2 ^ k)) (hw : (w : ℕ) = g r) :
    (R.filter (· < w)).card = r := by
  have hw' : w = R.orderEmbOfFin rfl ⟨r, hr⟩ := Fin.ext (by rw [h.val_orderEmbOfFin]; exact hw)
  have he : R.filter (· < w) = (Iio (⟨r, hr⟩ : Fin R.card)).map (R.orderEmbOfFin rfl).toEmbedding := by
    ext v
    simp only [mem_filter, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hv, hlt⟩
      have hr' : v ∈ Set.range (R.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hv
      obtain ⟨j, rfl⟩ := hr'
      exact ⟨j, by rw [hw'] at hlt; exact (R.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem R rfl j, by rw [hw']; exact (R.orderEmbOfFin rfl).lt_iff_lt.mpr hj⟩
  rw [he, card_map, Fin.card_Iio]

end Enum

/-! **A bag's own registers** -/

/-- The interval `[S, S + N)` minus the child subtrees `[S + a, S + a + L)` and
    `[S + a + L + m, S + a + 2L + m)`. -/
def Own (S a m L N w : ℕ) : Prop :=
  S ≤ w ∧ w < S + N ∧ ¬(S + a ≤ w ∧ w < S + a + L) ∧
    ¬(S + a + L + m ≤ w ∧ w < S + a + 2 * L + m)

/-- The `r`-th smallest element of `Own S a m L N`. -/
def ownEnum (S a m L r : ℕ) : ℕ :=
  S + r + (if a ≤ r then L else 0) + (if a + m ≤ r then L else 0)

/-- The rank of an element of `Own S a m L N`. -/
def ownRank (S a m L w : ℕ) : ℕ :=
  w - S - (if S + a + L ≤ w then L else 0) - (if S + a + 2 * L + m ≤ w then L else 0)

theorem ownEnum_strictMono (S a m L : ℕ) : StrictMono (ownEnum S a m L) := by
  intro r r' h
  simp only [ownEnum]
  split_ifs <;> omega

theorem ownEnum_eq_iff {S a m L N : ℕ} (hN : a + m + 2 * L ≤ N) (r w : ℕ) :
    (r < N - 2 * L ∧ ownEnum S a m L r = w) ↔ (Own S a m L N w ∧ ownRank S a m L w = r) := by
  simp only [ownEnum, ownRank, Own]
  constructor
  · rintro ⟨h1, h2⟩
    split_ifs at h2 ⊢ <;> omega
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    split_ifs at h5 ⊢ <;> omega

theorem own_iff_exists {S a m L N : ℕ} (hN : a + m + 2 * L ≤ N) (w : ℕ) :
    Own S a m L N w ↔ ∃ r < N - 2 * L, ownEnum S a m L r = w :=
  ⟨fun h ↦ ⟨_, ((ownEnum_eq_iff hN _ w).mpr ⟨h, rfl⟩).1, ((ownEnum_eq_iff hN _ w).mpr ⟨h, rfl⟩).2⟩,
    fun ⟨r, hr, he⟩ ↦ ((ownEnum_eq_iff hN r w).mp ⟨hr, he⟩).1⟩

/-- A set of registers given by `Own` is enumerated by `ownEnum`. -/
theorem Own.enum {R : Finset (Fin (2 ^ k))} {S a m L N : ℕ} (hN : a + m + 2 * L ≤ N)
    (hc : R.card = N - 2 * L) (hR : ∀ w, InN R w ↔ Own S a m L N w) :
    Enum R (ownEnum S a m L) :=
  ⟨ownEnum_strictMono S a m L, fun w ↦ by rw [hR, own_iff_exists hN, hc]⟩

/-- An existential over ranks with `ownEnum` is a condition on `ownRank`. -/
theorem exists_ownEnum_iff {S a m L N : ℕ} (hN : a + m + 2 * L ≤ N) (P : ℕ → Prop) (w : ℕ) :
    (∃ r < N - 2 * L, P r ∧ ownEnum S a m L r = w) ↔
      Own S a m L N w ∧ P (ownRank S a m L w) := by
  constructor
  · rintro ⟨r, hr, hP, he⟩
    obtain ⟨h1, h2⟩ := (ownEnum_eq_iff hN r w).mp ⟨hr, he⟩
    exact ⟨h1, h2 ▸ hP⟩
  · rintro ⟨h1, hP⟩
    obtain ⟨hr, he⟩ := (ownEnum_eq_iff hN _ w).mpr ⟨h1, rfl⟩
    exact ⟨_, hr, hP, he⟩

section own

variable {R : Finset (Fin (2 ^ k))} {S a m L N : ℕ} (hN : a + m + 2 * L ≤ N)
  (hc : R.card = N - 2 * L) (hR : ∀ w, InN R w ↔ Own S a m L N w)
include hN hc hR

theorem Own.inN_toParent (f w : ℕ) :
    InN (split R f).toParent w ↔ Own S a m L N w ∧
      (ownRank S a m L w < f ∨ f + 2 * ((N - 2 * L) / 2 - f) ≤ ownRank S a m L w) := by
  rw [(Own.enum hN hc hR).inN_toParent, hc]
  exact exists_ownEnum_iff hN (fun r ↦ r < f ∨ f + 2 * ((N - 2 * L) / 2 - f) ≤ r) w

theorem Own.inN_toLeft (f w : ℕ) :
    InN (split R f).toLeft w ↔ Own S a m L N w ∧
      (f ≤ ownRank S a m L w ∧ ownRank S a m L w < f + ((N - 2 * L) / 2 - f)) := by
  rw [(Own.enum hN hc hR).inN_toLeft, hc]
  exact exists_ownEnum_iff hN (fun r ↦ f ≤ r ∧ r < f + ((N - 2 * L) / 2 - f)) w

theorem Own.inN_toRight (f w : ℕ) :
    InN (split R f).toRight w ↔ Own S a m L N w ∧
      (f + ((N - 2 * L) / 2 - f) ≤ ownRank S a m L w ∧
        ownRank S a m L w < f + 2 * ((N - 2 * L) / 2 - f)) := by
  rw [(Own.enum hN hc hR).inN_toRight, hc]
  exact exists_ownEnum_iff hN
    (fun r ↦ f + ((N - 2 * L) / 2 - f) ≤ r ∧ r < f + 2 * ((N - 2 * L) / 2 - f)) w

/-- The rank of an own register is `ownRank`. -/
theorem Own.card_filter_lt (w : Fin (2 ^ k)) (hw : w ∈ R) :
    (R.filter (· < w)).card = ownRank S a m L w := by
  have hO := (hR w).mp ((inN_iff w).mpr hw)
  obtain ⟨hr, he⟩ := (ownEnum_eq_iff hN _ w).mpr ⟨hO, rfl⟩
  exact (Own.enum hN hc hR).card_filter_lt (hc ▸ hr) w he.symm

end own

end SplitRank

end
