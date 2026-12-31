module
/-
  # Block Networks

  The comparator network of the block halver. There are `R * N` wires, `R` rows of `N` columns.
  A round partitions the wires into `N` blocks, each with one wire per row, and runs a network on
  every block in parallel. Between rounds the row-`r` wire of a block comes from the block chosen
  by a permutation `P r`; for the halver, `P r` follows edge label `r % D` of an expander.

  Later rounds need not sort arbitrary blocks: rows with the same permutation come from one sorted
  block, so they are already in order, and a merging network is enough (`MergesRows`).

  Key results:
  - `blockNet_depth_le`: depth is that of one sorter plus `T` mergers
  - `blockNet_monotone`: on 0-1 inputs every block is sorted after each round
  - `zeros_succ`: how the numbers of zeros in the blocks evolve
-/

public import AKS.Halver.Defs
public import AKS.Sort.Depth
public import AKS.Sort.Monotone
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open Finset

/-! **Running one network on many disjoint sets of wires** -/

theorem ComparatorNetwork.exec_flatMap_scatterEmbed {m n : ℕ} {α ι : Type*} [LinearOrder α]
    (net : ComparatorNetwork m) (f : ι → Fin m ↪o Fin n)
    (hf : ∀ x y, x ≠ y → ∀ i j, f x i ≠ f y j) (xs : List ι) (hxs : xs.Nodup) (v : Fin n → α)
    {x : ι} (hx : x ∈ xs) (i : Fin m) :
    (⟨xs.flatMap fun x ↦ (net.scatterEmbed n (f x)).comparators⟩ : ComparatorNetwork n).exec v
      (f x i) = net.exec (v ∘ f x) i := by
  rw [exec_flatMap]
  induction xs generalizing v with
  | nil => simp at hx
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hxs
    rw [List.foldl_cons]
    have out : ∀ y, y ≠ x → f x i ∉ Set.range (f y) := by
      rintro y hy ⟨j, hj⟩
      exact hf y x hy j i hj
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [foldl_exec_outside, scatterEmbed_exec_inside]
      intro y hy c hc
      exact scatterEmbed_comparators_outside net n (f y) _ (out y fun h ↦ ha (h ▸ hy)) c hc
    · have hax : a ≠ x := fun h ↦ ha (h ▸ hx)
      rw [ih has _ hx]
      congr 1
      funext j
      exact scatterEmbed_exec_outside net n (f a) v _ fun ⟨k, hk⟩ ↦ hf a x hax k j hk

theorem depth_flatMap_scatterEmbed_le {m n : ℕ} {ι : Type*} (net : ComparatorNetwork m)
    (f : ι → Fin m ↪o Fin n) (hf : ∀ x y, x ≠ y → ∀ i j, f x i ≠ f y j) (xs : List ι)
    (hxs : xs.Nodup) :
    (⟨xs.flatMap fun x ↦ (net.scatterEmbed n (f x)).comparators⟩ : ComparatorNetwork n).depth ≤
      net.depth := by
  refine depth_flatMap_disjoint _ _ _ (fun x _ ↦ depth_scatterEmbed_le net n (f x)) ?_
  refine hxs.imp fun {a b} hab c₁ h₁ c₂ h₂ ↦ ?_
  simp only [ComparatorNetwork.scatterEmbed, List.mem_map] at h₁ h₂
  obtain ⟨c₁, -, rfl⟩ := h₁
  obtain ⟨c₂, -, rfl⟩ := h₂
  exact ⟨⟨hf a b hab _ _, hf a b hab _ _⟩, ⟨hf a b hab _ _, hf a b hab _ _⟩⟩

/-! **Blocks** -/

variable {R N : ℕ}

/-- The wire in row `r` and column `u`. Lower rows come first. -/
def wire (r : Fin R) (u : Fin N) : Fin (R * N) := finProdFinEquiv (r, u)

theorem wire_val (r : Fin R) (u : Fin N) : (wire r u).val = u.val + N * r.val := rfl

theorem wire_inj {r s : Fin R} {u v : Fin N} : wire r u = wire s v ↔ r = s ∧ u = v := by
  rw [wire, wire, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]

/-- The block with the wire in column `c r` of each row `r`. -/
def blockEmb (c : Fin R → Fin N) : Fin R ↪o Fin (R * N) :=
  OrderEmbedding.ofStrictMono (fun r ↦ wire r (c r)) fun r s h ↦ by
    rw [Fin.lt_def, wire_val, wire_val]
    have h' : N * (r.val + 1) ≤ N * s.val := Nat.mul_le_mul_left N h
    rw [Nat.mul_add_one] at h'
    have := (c r).isLt
    omega

theorem blockEmb_apply (c : Fin R → Fin N) (r : Fin R) : blockEmb c r = wire r (c r) := rfl

/-- Run `net` on every block, where block `w` has the wire in column `U r w` of row `r`. -/
def blockRound (net : ComparatorNetwork R) (U : Fin R → Equiv.Perm (Fin N)) :
    ComparatorNetwork (R * N) :=
  ⟨(List.finRange N).flatMap fun w ↦
    (net.scatterEmbed (R * N) (blockEmb fun r ↦ U r w)).comparators⟩

theorem blockEmb_disjoint (U : Fin R → Equiv.Perm (Fin N)) (x y : Fin N) (h : x ≠ y)
    (i j : Fin R) : blockEmb (fun r ↦ U r x) i ≠ blockEmb (fun r ↦ U r y) j := by
  rw [blockEmb_apply, blockEmb_apply, Ne, wire_inj]
  rintro ⟨rfl, e⟩
  exact h ((U i).injective e)

theorem blockRound_exec {α : Type*} [LinearOrder α] (net : ComparatorNetwork R)
    (U : Fin R → Equiv.Perm (Fin N)) (v : Fin (R * N) → α) (r : Fin R) (w : Fin N) :
    (blockRound net U).exec v (wire r (U r w)) = net.exec (fun r ↦ v (wire r (U r w))) r :=
  net.exec_flatMap_scatterEmbed (fun w ↦ blockEmb fun r ↦ U r w) (blockEmb_disjoint U) _
    (List.nodup_finRange N) v (List.mem_finRange w) r

theorem blockRound_depth_le (net : ComparatorNetwork R) (U : Fin R → Equiv.Perm (Fin N)) :
    (blockRound net U).depth ≤ net.depth :=
  depth_flatMap_scatterEmbed_le net _ (blockEmb_disjoint U) _ (List.nodup_finRange N)

/-! **Rounds** -/

/-- The column of the row-`r` wire of each block at round `t`. Round `t + 1` reroutes the rows
    of block `w` along `P t r`. -/
def route (P : ℕ → Fin R → Equiv.Perm (Fin N)) : ℕ → Fin R → Equiv.Perm (Fin N)
  | 0 => fun _ ↦ 1
  | t + 1 => fun r ↦ route P t r * P t r

theorem route_succ (P : ℕ → Fin R → Equiv.Perm (Fin N)) (t : ℕ) (r : Fin R) (w : Fin N) :
    route P (t + 1) r w = route P t r (P t r w) := rfl

/-- Sort every block, then `T` times reroute and merge, with merger `merger t` and rerouting
    `P t` in round `t + 1`. -/
def blockNet (sorter : ComparatorNetwork R) (merger : ℕ → ComparatorNetwork R)
    (P : ℕ → Fin R → Equiv.Perm (Fin N)) : ℕ → ComparatorNetwork (R * N)
  | 0 => blockRound sorter (route P 0)
  | T + 1 => ⟨(blockNet sorter merger P T).comparators ++
      (blockRound (merger T) (route P (T + 1))).comparators⟩

theorem blockNet_depth_le (sorter : ComparatorNetwork R) (merger : ℕ → ComparatorNetwork R)
    (P : ℕ → Fin R → Equiv.Perm (Fin N)) (T : ℕ) :
    (blockNet sorter merger P T).depth ≤ sorter.depth + ∑ t ∈ range T, (merger t).depth := by
  induction T with
  | zero => simpa [blockNet] using blockRound_depth_le sorter _
  | succ T ih =>
    have h := depth_append (blockNet sorter merger P T) (blockRound (merger T) (route P (T + 1)))
    have m := blockRound_depth_le (merger T) (route P (T + 1))
    rw [sum_range_succ]
    exact h.trans (by omega)

theorem blockNet_depth_le_const (sorter merger : ComparatorNetwork R)
    (P : ℕ → Fin R → Equiv.Perm (Fin N)) (T : ℕ) :
    (blockNet sorter (fun _ ↦ merger) P T).depth ≤ sorter.depth + T * merger.depth := by
  have h := blockNet_depth_le sorter (fun _ ↦ merger) P T
  rwa [sum_const, card_range, smul_eq_mul] at h

/-- `net` sorts every 0-1 input whose rows with the same permutation are in order. -/
def MergesRows (net : ComparatorNetwork R) (P : Fin R → Equiv.Perm (Fin N)) : Prop :=
  ∀ v : Fin R → Bool, (∀ r s, r ≤ s → P r = P s → v r ≤ v s) → Monotone (net.exec v)

variable {sorter : ComparatorNetwork R} {merger : ℕ → ComparatorNetwork R}
  {P : ℕ → Fin R → Equiv.Perm (Fin N)}

/-- Row `r` of block `w` after round `t`. -/
def blockOut (sorter : ComparatorNetwork R) (merger : ℕ → ComparatorNetwork R)
    (P : ℕ → Fin R → Equiv.Perm (Fin N))
    (v : Fin (R * N) → Bool) (t : ℕ) (w : Fin N) (r : Fin R) : Bool :=
  (blockNet sorter merger P t).exec v (wire r (route P t r w))

theorem blockOut_succ (v : Fin (R * N) → Bool) (t : ℕ) (w : Fin N) :
    blockOut sorter merger P v (t + 1) w =
      (merger t).exec fun r ↦ blockOut sorter merger P v t (P t r w) r := by
  funext r
  unfold blockOut
  rw [blockNet, ComparatorNetwork.exec_append, blockRound_exec]
  simp only [route_succ]

theorem blockOut_monotone (hs : ∀ v : Fin R → Bool, Monotone (sorter.exec v))
    (hm : ∀ t, MergesRows (merger t) (P t)) (v : Fin (R * N) → Bool) (t : ℕ) (w : Fin N) :
    Monotone (blockOut sorter merger P v t w) := by
  induction t generalizing w with
  | zero =>
    have e : blockOut sorter merger P v 0 w = sorter.exec fun r ↦ v (wire r (route P 0 r w)) :=
      funext fun r ↦ blockRound_exec sorter (route P 0) v r w
    rw [e]
    exact hs _
  | succ t ih =>
    rw [blockOut_succ]
    refine hm t _ fun r s rs e ↦ ?_
    rw [e]
    exact ih _ rs

/-! **Counting zeros** -/

/-- The number of zeros. -/
def countZeros {n : ℕ} (v : Fin n → Bool) : ℕ := #{i | v i = false}

theorem countZeros_le {n : ℕ} (v : Fin n → Bool) : countZeros v ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- A sorted 0-1 vector has its zeros first. -/
theorem Monotone.eq_false_iff_lt {n : ℕ} {v : Fin n → Bool} (hv : Monotone v) (i : Fin n) :
    v i = false ↔ i.val < countZeros v := by
  constructor
  · intro h
    have s : Finset.Iic i ⊆ ({j | v j = false} : Finset (Fin n)) := fun j hj ↦ by
      simp only [mem_filter, mem_univ, true_and]
      exact Bool.eq_false_of_le_false (h ▸ hv (Finset.mem_Iic.mp hj))
    have c := card_le_card s
    rw [Fin.card_Iic] at c
    exact c
  · intro h
    by_contra t
    rw [Bool.not_eq_false] at t
    have s : ({j | v j = false} : Finset (Fin n)) ⊆ Finset.Iio i := fun j hj ↦ by
      simp only [mem_filter, mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra ij
      have := hv (not_lt.mp ij)
      rw [t, hj] at this
      exact absurd this (by decide)
    have c := card_le_card s
    rw [Fin.card_Iio] at c
    exact absurd h (not_lt.mpr c)

theorem countZeros_exec {n : ℕ} (net : ComparatorNetwork n) (v : Fin n → Bool) :
    countZeros (net.exec v) = countZeros v := by
  have h : ∀ u : Fin n → Bool, countZeros u + countOnes u = n := fun u ↦ by
    have := Finset.card_filter_add_card_filter_not (s := univ) fun i ↦ u i = false
    simpa [countZeros, countOnes] using this
  have a := h (net.exec v)
  rw [network_preserves_countOnes] at a
  have b := h v
  omega

/-- Zeros of block `w` after round `t`. -/
def zeros (sorter : ComparatorNetwork R) (merger : ℕ → ComparatorNetwork R)
    (P : ℕ → Fin R → Equiv.Perm (Fin N))
    (v : Fin (R * N) → Bool) (t : ℕ) (w : Fin N) : ℕ :=
  countZeros (blockOut sorter merger P v t w)

/-- Block `w` takes row `r` from block `P r w`, which has a zero there if `r` is less than its
    number of zeros. -/
theorem zeros_succ (hs : ∀ v : Fin R → Bool, Monotone (sorter.exec v))
    (hm : ∀ t, MergesRows (merger t) (P t)) (v : Fin (R * N) → Bool) (t : ℕ) (w : Fin N) :
    zeros sorter merger P v (t + 1) w = #{r | r.val < zeros sorter merger P v t (P t r w)} := by
  rw [zeros, blockOut_succ, countZeros_exec, countZeros]
  exact congrArg card (filter_congr fun r _ ↦
    (blockOut_monotone hs hm v t (P t r w)).eq_false_iff_lt r)

end
