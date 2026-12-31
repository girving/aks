module
/-
  # Bitonic Sort as XOR Layers

  On `2^k` wires every layer of bitonic sort pairs wire `w` with `w ^^^ m` for one mask `m`:
  stage `s` is a cross layer with mask `2^s - 1`, then compare layers with masks
  `2^(s-2), …, 1`. `xorNet k ms` is the network of the mask list `ms`, and
  `xorNet_sortMasks_equiv` shows the masks `sortMasks k` give a network equivalent to
  `bitonicSort k` (up to swapping comparators on disjoint wires).
-/

public import AKS.Uniform.Xor

@[expose] public section

namespace Uniform

/-! **Shifted networks** -/

theorem shiftEmbed_flatten {m n off : ℕ} (h : off + m ≤ n) (L : List (List (Comparator m))) :
    ((⟨L.flatten⟩ : ComparatorNetwork m).shiftEmbed n off h).comparators =
      (L.map fun l ↦ ((⟨l⟩ : ComparatorNetwork m).shiftEmbed n off h).comparators).flatten := by
  simp [ComparatorNetwork.shiftEmbed, List.map_flatten]

theorem mem_shiftEmbed {m n off : ℕ} {h : off + m ≤ n} {net : ComparatorNetwork m}
    {c : Comparator n} (hc : c ∈ (net.shiftEmbed n off h).comparators) :
    off ≤ c.i.val ∧ c.j.val < off + m := by
  simp only [ComparatorNetwork.shiftEmbed, List.mem_map] at hc
  obtain ⟨c', _, rfl⟩ := hc
  exact ⟨by simp, by simp⟩

/-- Comparators in disjoint wire ranges do not overlap. -/
theorem not_overlaps_of_lt {n : ℕ} {c d : Comparator n} (h : c.j.val < d.i.val) :
    ¬c.overlaps d := by
  have hc := c.h; have hd := d.h
  simp only [Fin.lt_def] at hc hd
  unfold Comparator.overlaps
  intro ho
  rcases ho with e | e | e | e <;> (have := congrArg Fin.val e; omega)

theorem NetEquiv.shiftEmbed {m n : ℕ} {a b : ComparatorNetwork m} (hab : NetEquiv a b) (off : ℕ)
    (h : off + m ≤ n) : NetEquiv (a.shiftEmbed n off h) (b.shiftEmbed n off h) := by
  refine CEquiv.map _ (fun c c' hcc ho ↦ hcc ?_) hab
  unfold Comparator.overlaps at ho ⊢
  simpa [Fin.ext_iff] using ho

/-! **XOR networks** -/

/-- The network of the `XOR` layers with masks `ms` on `2^k` wires. -/
def xorNet (k : ℕ) (ms : List ℕ) : ComparatorNetwork (2 ^ k) :=
  (⟨ms.map (Layer.xor k)⟩ : Layered (2 ^ k)).net

theorem xorNet_comparators (k : ℕ) (ms : List ℕ) :
    (xorNet k ms).comparators = (ms.map fun m ↦ (Layer.xor k m).comparators).flatten := by
  simp [xorNet, Layered.net, Function.comp_def]

theorem xorNet_eq (k : ℕ) (ms : List ℕ) :
    xorNet k ms = ⟨(ms.map fun m ↦ (Layer.xor k m).comparators).flatten⟩ := by
  rw [← xorNet_comparators]

theorem xorNet_append (k : ℕ) (ms ms' : List ℕ) :
    (xorNet k (ms ++ ms')).comparators = (xorNet k ms).comparators ++ (xorNet k ms').comparators := by
  simp [xorNet_comparators]

theorem xorNet_cons (k m : ℕ) (ms : List ℕ) :
    (xorNet k (m :: ms)).comparators = (Layer.xor k m).comparators ++ (xorNet k ms).comparators := by
  simp [xorNet_comparators]

theorem two_pow_le_succ (k : ℕ) : 0 + 2 ^ k ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
theorem two_pow_add_le_succ (k : ℕ) : 2 ^ k + 2 ^ k ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega

/-- Masks below `2^k`, run on `2^(k+1)` wires, act on both halves at once: the network is
    equivalent to the left copy followed by the right copy. -/
theorem xorNet_lift {k : ℕ} (ms : List ℕ) (hms : ∀ m ∈ ms, m < 2 ^ k) :
    NetEquiv (xorNet (k + 1) ms)
      ⟨((xorNet k ms).shiftEmbed (2 ^ (k + 1)) 0 (two_pow_le_succ k)).comparators ++
        ((xorNet k ms).shiftEmbed (2 ^ (k + 1)) (2 ^ k) (two_pow_add_le_succ k)).comparators⟩ := by
  set Lf : ℕ → List (Comparator (2 ^ (k + 1))) := fun m ↦
    ((⟨(Layer.xor k m).comparators⟩ : ComparatorNetwork (2 ^ k)).shiftEmbed (2 ^ (k + 1)) 0
      (two_pow_le_succ k)).comparators
  set Rf : ℕ → List (Comparator (2 ^ (k + 1))) := fun m ↦
    ((⟨(Layer.xor k m).comparators⟩ : ComparatorNetwork (2 ^ k)).shiftEmbed (2 ^ (k + 1)) (2 ^ k)
      (two_pow_add_le_succ k)).comparators
  have e : (xorNet (k + 1) ms).comparators = (List.zipWith (· ++ ·) (ms.map Lf) (ms.map Rf)).flatten := by
    rw [xorNet_comparators]
    congr 1
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.map_cons, List.zipWith_cons_cons]
      rw [ih fun m' hm' ↦ hms m' (List.mem_cons_of_mem _ hm')]
      congr 1
      exact Layer.xor_comparators_halves (hms m (by simp))
  unfold NetEquiv
  dsimp only
  rw [e, xorNet_eq k ms, shiftEmbed_flatten, shiftEmbed_flatten, List.map_map, List.map_map]
  refine (CEquiv.flatten_zip (by simp) ?_).symm
  intro x hx y hy c hc d hd
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨m', _, rfl⟩ := List.mem_map.mp hy
  have h1 := mem_shiftEmbed hc
  have h2 := mem_shiftEmbed hd
  have := d.h; simp only [Fin.lt_def] at this
  exact not_overlaps_of_lt (by omega)

/-! **Bitonic masks** -/

/-- Masks of `bitonicMerge k`: `2^(k-1), …, 2, 1`. -/
def mergeMasks : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: mergeMasks k

/-- Masks of `bitonicSort k`: for each stage `s = 1 … k`, the cross mask `2^s - 1` and then
    `mergeMasks (s - 1)`. -/
def sortMasks : ℕ → List ℕ
  | 0 => []
  | k + 1 => sortMasks k ++ ((2 ^ (k + 1) - 1) :: mergeMasks k)

theorem mergeMasks_lt : ∀ {k m : ℕ}, m ∈ mergeMasks k → m < 2 ^ k
  | 0, _, h => by simp [mergeMasks] at h
  | k + 1, m, h => by
    simp only [mergeMasks, List.mem_cons] at h
    have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rcases h with rfl | h
    · exact this
    · exact (mergeMasks_lt h).trans this

theorem sortMasks_lt : ∀ {k m : ℕ}, m ∈ sortMasks k → m < 2 ^ k
  | 0, _, h => by simp [sortMasks] at h
  | k + 1, m, h => by
    simp only [sortMasks, List.mem_append, List.mem_cons] at h
    have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hp : 0 < 2 ^ (k + 1) := by positivity
    rcases h with h | rfl | h
    · exact (sortMasks_lt h).trans this
    · omega
    · exact (mergeMasks_lt h).trans this

theorem length_mergeMasks (k : ℕ) : (mergeMasks k).length = k := by
  induction k <;> simp [mergeMasks, *]

theorem length_sortMasks (k : ℕ) : (sortMasks k).length = k * (k + 1) / 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sortMasks, List.length_append, List.length_cons, length_mergeMasks, ih]
    have : k * (k + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self k)
    have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

/-! **Equivalence with bitonic sort** -/

theorem xorNet_mergeMasks_equiv : ∀ k, NetEquiv (xorNet k (mergeMasks k)) (bitonicMerge k)
  | 0 => CEquiv.refl _
  | k + 1 => by
    have hl := xorNet_lift (k := k) (mergeMasks k) fun _ ↦ mergeMasks_lt
    have ih := xorNet_mergeMasks_equiv k
    unfold NetEquiv at hl ⊢
    rw [mergeMasks, xorNet_cons, Layer.xor_comparators_compare]
    show CEquiv _ ((bitonicCompareLayer k).comparators ++ _ ++ _)
    rw [List.append_assoc]
    refine CEquiv.append_left _ (hl.trans (CEquiv.append ?_ ?_))
    · exact NetEquiv.shiftEmbed ih 0 _
    · exact NetEquiv.shiftEmbed ih _ _

theorem xorNet_sortMasks_equiv : ∀ k, NetEquiv (xorNet k (sortMasks k)) (bitonicSort k)
  | 0 => CEquiv.refl _
  | k + 1 => by
    have hs := xorNet_lift (k := k) (sortMasks k) fun _ ↦ sortMasks_lt
    have hm := xorNet_lift (k := k) (mergeMasks k) fun _ ↦ mergeMasks_lt
    have ih := xorNet_sortMasks_equiv k
    have im := xorNet_mergeMasks_equiv k
    unfold NetEquiv at hs hm ⊢
    rw [sortMasks, xorNet_append, xorNet_cons, Layer.xor_comparators_cross]
    show CEquiv _ (_ ++ _ ++ (bitonicCrossLayer k).comparators ++ _ ++ _)
    have := CEquiv.append
      (hs.trans (CEquiv.append (NetEquiv.shiftEmbed ih 0 _) (NetEquiv.shiftEmbed ih _ _)))
      (CEquiv.append_left (bitonicCrossLayer k).comparators
        (hm.trans (CEquiv.append (NetEquiv.shiftEmbed im 0 _) (NetEquiv.shiftEmbed im _ _))))
    simpa only [List.append_assoc] using this

end Uniform

end
