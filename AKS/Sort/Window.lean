module
/-
  # Networks on a Window of Wires

  `ComparatorNetwork.window net lo n` keeps the comparators of `net` with both ends in the wires
  `[lo, lo + n)`, renumbered from `0`. On 0-1 inputs whose wires below the window are `false` and
  above it `true`, as for padding with `⊥` and `⊤`, the window computes exactly what `net`
  computes there.

  Key results:
  - `window_exec`: the window agrees with `net` on padded 0-1 inputs
  - `window_depth_le`: depth does not grow
-/

public import AKS.Sort.Depth
public import Mathlib.Data.Fintype.Card

@[expose] public section

open Finset

variable {M n : ℕ}

/-- Keep a comparator if both ends are in `[lo, lo + n)`, renumbered from `0`. -/
def windowFilter (lo n : ℕ) (c : Comparator M) : Option (Comparator n) :=
  if h : lo ≤ c.i.val ∧ c.j.val < lo + n then
    have h1 := h.1
    have h2 := h.2
    have ij : c.i.val < c.j.val := c.h
    some ⟨⟨c.i.val - lo, by omega⟩, ⟨c.j.val - lo, by omega⟩, Fin.mk_lt_mk.mpr (by omega)⟩
  else none

/-- The comparators of `net` inside the wires `[lo, lo + n)`. -/
def ComparatorNetwork.window (net : ComparatorNetwork M) (lo n : ℕ) : ComparatorNetwork n :=
  ⟨net.comparators.filterMap (windowFilter lo n)⟩

/-- A window wire as a wire of the whole network. -/
def windowWire (lo : ℕ) (h : lo + n ≤ M) (i : Fin n) : Fin M := ⟨lo + i.val, by omega⟩

theorem windowWire_inj {lo : ℕ} {h : lo + n ≤ M} {a b : Fin n} :
    windowWire lo h a = windowWire lo h b ↔ a = b := by
  simp only [windowWire, Fin.ext_iff]
  omega

/-- `windowWire` as an embedding. -/
def windowEmb (lo : ℕ) (h : lo + n ≤ M) : Fin n ↪ Fin M :=
  ⟨windowWire lo h, fun _ _ e ↦ windowWire_inj.mp e⟩

theorem windowEmb_apply {lo : ℕ} (h : lo + n ≤ M) (i : Fin n) :
    windowEmb lo h i = windowWire lo h i := rfl

theorem windowFilter_some {lo : ℕ} {c : Comparator M} {d : Comparator n}
    (e : windowFilter lo n c = some d) :
    lo ≤ c.i.val ∧ c.j.val < lo + n ∧ d.i.val = c.i.val - lo ∧ d.j.val = c.j.val - lo := by
  unfold windowFilter at e
  split_ifs at e with h
  cases e
  exact ⟨h.1, h.2, rfl, rfl⟩

theorem windowFilter_none {lo : ℕ} {c : Comparator M} (e : windowFilter lo n c = none) :
    ¬(lo ≤ c.i.val ∧ c.j.val < lo + n) := by
  unfold windowFilter at e
  split_ifs at e with h
  exact h

/-! **Values** -/

/-- `false` below the window and `true` above it. -/
def Padded (lo n : ℕ) (v : Fin M → Bool) : Prop :=
  (∀ x : Fin M, x.val < lo → v x = false) ∧ (∀ x : Fin M, lo + n ≤ x.val → v x = true)

theorem Padded.apply {lo : ℕ} {v : Fin M → Bool} (hv : Padded lo n v) (c : Comparator M) :
    Padded lo n (c.apply v) := by
  have ij : c.i.val < c.j.val := c.h
  constructor
  · intro x hx
    unfold Comparator.apply
    by_cases hi : x = c.i
    · rw [ite_eq_left hi, hv.1 c.i (hi ▸ hx)]
      cases v c.j <;> rfl
    · by_cases hj : x = c.j
      · rw [ite_eq_right hi, ite_eq_left hj, hv.1 c.i (by rw [hj] at hx; omega),
          hv.1 c.j (hj ▸ hx), max_self]
      · rw [ite_eq_right hi, ite_eq_right hj, hv.1 x hx]
  · intro x hx
    unfold Comparator.apply
    by_cases hi : x = c.i
    · rw [ite_eq_left hi, hv.2 c.i (hi ▸ hx), hv.2 c.j (by rw [hi] at hx; omega), min_self]
    · by_cases hj : x = c.j
      · rw [ite_eq_right hi, ite_eq_left hj, hv.2 c.j (hj ▸ hx)]
        cases v c.i <;> rfl
      · rw [ite_eq_right hi, ite_eq_right hj, hv.2 x hx]

theorem Padded.exec {lo : ℕ} {v : Fin M → Bool} (hv : Padded lo n v) (net : ComparatorNetwork M) :
    Padded lo n (net.exec v) := by
  unfold ComparatorNetwork.exec
  induction net.comparators generalizing v with
  | nil => exact hv
  | cons c cs ih => exact ih (hv.apply c)

/-- Pad a 0-1 input with `false` below the window and `true` above it. -/
def padBool (lo n : ℕ) (u : Fin n → Bool) (x : Fin M) : Bool :=
  if h0 : x.val < lo then false else if h : x.val < lo + n then u ⟨x.val - lo, by omega⟩ else true

theorem padBool_padded (lo : ℕ) (u : Fin n → Bool) : Padded (M := M) lo n (padBool lo n u) :=
  ⟨fun x hx ↦ by simp [padBool, hx],
    fun x hx ↦ by simp [padBool, show ¬x.val < lo by omega, show ¬x.val < lo + n by omega]⟩

theorem padBool_window {lo : ℕ} (h : lo + n ≤ M) (u : Fin n → Bool) (i : Fin n) :
    padBool lo n u (windowWire lo h i) = u i := by
  have hi := i.isLt
  simp [padBool, windowWire, show ¬lo + i.val < lo by omega, show lo + i.val < lo + n by omega]

/-- The window wires where `p` holds, and the wires below the window. -/
theorem card_padBool {lo : ℕ} (h : lo + n ≤ M) (u : Fin n → Bool) (b : Bool) :
    #{x : Fin M | padBool lo n u x = b} =
      #{x : Fin M | x.val < lo ∧ b = false} + #{x : Fin M | lo + n ≤ x.val ∧ b = true} +
        #{i : Fin n | u i = b} := by
  classical
  have e : univ.filter (fun x : Fin M ↦ padBool lo n u x = b) =
      (univ.filter (fun x : Fin M ↦ x.val < lo ∧ b = false) ∪
        univ.filter (fun x : Fin M ↦ lo + n ≤ x.val ∧ b = true)) ∪
        (univ.filter (fun i : Fin n ↦ u i = b)).map (windowEmb lo h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      windowEmb_apply]
    constructor
    · intro hx
      by_cases a : x.val < lo
      · simp only [padBool, a, dite_true] at hx
        exact .inl (.inl ⟨a, by simpa [eq_comm] using hx⟩)
      · by_cases c : x.val < lo + n
        · refine .inr ⟨⟨x.val - lo, by omega⟩, ?_, Fin.ext (by simp only [windowWire]; omega)⟩
          simpa [padBool, a, c] using hx
        · simp [padBool, a, c] at hx
          exact .inl (.inr ⟨by omega, by simpa [eq_comm] using hx⟩)
    · rintro ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨i, hi, rfl⟩)
      · simp [padBool, a]
      · simp [padBool, show ¬x.val < lo by omega, show ¬x.val < lo + n by omega]
      · rw [padBool_window h, hi]
  rw [e, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_map]
  · rw [Finset.disjoint_left]
    rintro x hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    omega
  · rw [Finset.disjoint_left]
    rintro x hx hy
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      windowEmb_apply] at hx hy
    obtain ⟨i, -, rfl⟩ := hy
    have := i.isLt
    have w : (windowWire lo h i).val = lo + i.val := rfl
    omega

/-- A comparator with an end outside the window leaves the window alone. -/
theorem Padded.apply_outside {lo : ℕ} {v : Fin M → Bool} (hv : Padded lo n v) (h : lo + n ≤ M)
    (c : Comparator M) (hc : ¬(lo ≤ c.i.val ∧ c.j.val < lo + n)) (i : Fin n) :
    c.apply v (windowWire lo h i) = v (windowWire lo h i) := by
  have ij : c.i.val < c.j.val := c.h
  have wi : (windowWire lo h i).val = lo + i.val := rfl
  have iv := i.isLt
  unfold Comparator.apply
  by_cases hi : windowWire lo h i = c.i
  · have := congrArg Fin.val hi
    rw [ite_eq_left hi, hi, hv.2 c.j (by omega)]
    cases v c.i <;> rfl
  · by_cases hj : windowWire lo h i = c.j
    · have := congrArg Fin.val hj
      rw [ite_eq_right hi, ite_eq_left hj, hj, hv.1 c.i (by omega)]
      cases v c.j <;> rfl
    · rw [ite_eq_right hi, ite_eq_right hj]

theorem window_exec_foldl {lo : ℕ} (h : lo + n ≤ M) (cs : List (Comparator M)) (V : Fin M → Bool)
    (v : Fin n → Bool) (hV : Padded lo n V) (agree : ∀ i, V (windowWire lo h i) = v i) :
    Padded lo n (cs.foldl (fun acc c ↦ c.apply acc) V) ∧
      ∀ i, cs.foldl (fun acc c ↦ c.apply acc) V (windowWire lo h i) =
        (cs.filterMap (windowFilter lo n)).foldl (fun acc c ↦ c.apply acc) v i := by
  induction cs generalizing V v with
  | nil => exact ⟨hV, agree⟩
  | cons c cs ih =>
    simp only [List.foldl_cons, List.filterMap_cons]
    cases e : windowFilter lo n c with
    | none =>
      exact ih _ v (hV.apply c) fun i ↦
        (hV.apply_outside h c (windowFilter_none e) i).trans (agree i)
    | some d =>
      obtain ⟨h1, h2, di, dj⟩ := windowFilter_some e
      have ij : c.i.val < c.j.val := c.h
      simp only [List.foldl_cons]
      refine ih _ _ (hV.apply c) fun i ↦ ?_
      have ci : windowWire lo h d.i = c.i := Fin.ext (by
        rw [show (windowWire lo h d.i).val = lo + d.i.val from rfl]; omega)
      have cj : windowWire lo h d.j = c.j := Fin.ext (by
        rw [show (windowWire lo h d.j).val = lo + d.j.val from rfl]; omega)
      have hi : windowWire lo h i = c.i ↔ i = d.i := by rw [← ci, windowWire_inj]
      have hj : windowWire lo h i = c.j ↔ i = d.j := by rw [← cj, windowWire_inj]
      have vi : V c.i = v d.i := by rw [← ci, agree]
      have vj : V c.j = v d.j := by rw [← cj, agree]
      simp only [Comparator.apply, hi, hj, vi, vj, agree]

/-- On padded 0-1 inputs the window computes exactly what the whole network computes. -/
theorem window_exec {lo : ℕ} (h : lo + n ≤ M) (net : ComparatorNetwork M) (V : Fin M → Bool)
    (v : Fin n → Bool) (hV : Padded lo n V) (agree : ∀ i, V (windowWire lo h i) = v i)
    (i : Fin n) : net.exec V (windowWire lo h i) = (net.window lo n).exec v i :=
  (window_exec_foldl h net.comparators V v hV agree).2 i

/-! **Depth** -/

theorem depthStep_fst (W : Fin M → ℕ) (D : ℕ) (c : Comparator M) (x : Fin M) :
    (depthStep (W, D) c).1 x = if x = c.j then max (W c.i) (W c.j) + 1
      else if x = c.i then max (W c.i) (W c.j) + 1 else W x := by
  simp only [depthStep, Function.update_apply]

theorem depthStep_snd (W : Fin M → ℕ) (D : ℕ) (c : Comparator M) :
    (depthStep (W, D) c).2 = max D (max (W c.i) (W c.j) + 1) := rfl

theorem le_depthStep_fst (W : Fin M → ℕ) (D : ℕ) (c : Comparator M) (x : Fin M) :
    W x ≤ (depthStep (W, D) c).1 x := by
  rw [depthStep_fst]
  split_ifs with a b
  · rw [a]; exact (le_max_right _ _).trans (Nat.le_succ _)
  · rw [b]; exact (le_max_left _ _).trans (Nat.le_succ _)
  · exact le_rfl

theorem window_depth_foldl {lo : ℕ} (h : lo + n ≤ M) (cs : List (Comparator M))
    (W : Fin M → ℕ) (D : ℕ) (w : Fin n → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ W (windowWire lo h i))
    (hd : d ≤ D) :
    ((cs.filterMap (windowFilter lo n)).foldl depthStep (w, d)).2 ≤
      (cs.foldl depthStep (W, D)).2 := by
  induction cs generalizing W D w d with
  | nil => exact hd
  | cons c cs ih =>
    simp only [List.foldl_cons, List.filterMap_cons]
    have upD : D ≤ (depthStep (W, D) c).2 := by rw [depthStep_snd]; exact le_max_left _ _
    cases e : windowFilter lo n c with
    | none =>
      exact ih _ _ w d (fun i ↦ (hw i).trans (le_depthStep_fst W D c _)) (hd.trans upD)
    | some e' =>
      obtain ⟨h1, h2, di, dj⟩ := windowFilter_some e
      have ij : c.i.val < c.j.val := c.h
      simp only [List.foldl_cons]
      have ci : windowWire lo h e'.i = c.i := Fin.ext (by
        rw [show (windowWire lo h e'.i).val = lo + e'.i.val from rfl]; omega)
      have cj : windowWire lo h e'.j = c.j := Fin.ext (by
        rw [show (windowWire lo h e'.j).val = lo + e'.j.val from rfl]; omega)
      have hi : ∀ i, windowWire lo h i = c.i ↔ i = e'.i := fun i ↦ by rw [← ci, windowWire_inj]
      have hj : ∀ i, windowWire lo h i = c.j ↔ i = e'.j := fun i ↦ by rw [← cj, windowWire_inj]
      have wi := hw e'.i
      have wj := hw e'.j
      rw [ci] at wi
      rw [cj] at wj
      have t : max (w e'.i) (w e'.j) + 1 ≤ max (W c.i) (W c.j) + 1 :=
        Nat.succ_le_succ (max_le_max wi wj)
      refine ih _ _ _ _ (fun i ↦ ?_) ?_
      · simp only [Function.update_apply, hi, hj]
        split_ifs
        · exact t
        · exact t
        · exact hw i
      · exact max_le_max hd t

theorem window_depth_le {lo : ℕ} (h : lo + n ≤ M) (net : ComparatorNetwork M) :
    (net.window lo n).depth ≤ net.depth :=
  window_depth_foldl h net.comparators _ _ _ _ (fun _ ↦ Nat.zero_le _) le_rfl

end
