module
/-
  # The Run Merger, Layer by Layer

  `runMerger` (`AKS/Halver/BlockMerge.lean`) is the last `l` stages of bitonic sort with its
  wires placed by `slotRow` and untangled. Here it is a placed layered network:
  `runsLayered a l` is `bitonicRuns a l` as `XOR` layers (`xorNet_runsMasks_equiv`), and
  `mergerLayered D R a l` places it and cuts it down to `R` wires, equivalent to `runMerger`
  (`mergerLayered_equiv`).
-/

public import AKS.Halver.BlockMerge
public import AKS.Uniform.BitonicMath
public import AKS.Uniform.Place
public import AKS.Uniform.Restrict

@[expose] public section

namespace Uniform

/-- Masks of `bitonicRuns a l`: stages `a + 1, …, a + l` of `sortMasks`. -/
def runsMasks (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | l + 1 => runsMasks a l ++ ((2 ^ (a + l + 1) - 1) :: mergeMasks (a + l))

theorem sortMasks_add (a : ℕ) : ∀ l, sortMasks (a + l) = sortMasks a ++ runsMasks a l
  | 0 => by simp [runsMasks]
  | l + 1 => by
    rw [← Nat.add_assoc, sortMasks, sortMasks_add a l, runsMasks, List.append_assoc]

theorem runsMasks_lt {a l m : ℕ} (h : m ∈ runsMasks a l) : m < 2 ^ (a + l) :=
  sortMasks_lt (by rw [sortMasks_add]; exact List.mem_append_right _ h)

theorem xorNet_runsMasks_equiv (a : ℕ) :
    ∀ l, NetEquiv (xorNet (a + l) (runsMasks a l)) (bitonicRuns a l)
  | 0 => CEquiv.refl _
  | l + 1 => by
    have hs := xorNet_lift (k := a + l) (runsMasks a l) fun _ ↦ runsMasks_lt
    have hm := xorNet_lift (k := a + l) (mergeMasks (a + l)) fun _ ↦ mergeMasks_lt
    have ih := xorNet_runsMasks_equiv a l
    have im := xorNet_mergeMasks_equiv (a + l)
    show NetEquiv (xorNet (a + l + 1) (runsMasks a (l + 1))) (bitonicRuns a (l + 1))
    unfold NetEquiv at hs hm ⊢
    rw [runsMasks, xorNet_append, xorNet_cons, Layer.xor_comparators_cross]
    show CEquiv _ (_ ++ _ ++ (bitonicCrossLayer (a + l)).comparators ++ _ ++ _)
    have := CEquiv.append
      (hs.trans (CEquiv.append (NetEquiv.shiftEmbed ih 0 _) (NetEquiv.shiftEmbed ih _ _)))
      (CEquiv.append_left (bitonicCrossLayer (a + l)).comparators
        (hm.trans (CEquiv.append (NetEquiv.shiftEmbed im 0 _) (NetEquiv.shiftEmbed im _ _))))
    simpa only [List.append_assoc] using this

/-- `bitonicRuns a l` as layers. -/
def runsLayered (a l : ℕ) : Layered (2 ^ (a + l)) := ⟨(runsMasks a l).map (Layer.xor (a + l))⟩

/-- The run merger as a layered network: `runsLayered` placed by `slotRow`, cut down to `R`. -/
def mergerLayered (D R a l : ℕ) : Layered R :=
  ((runsLayered a l).place (slotRow D R a l) slotRow_injective).restrict R (Nat.le_add_right _ _)

theorem mergerLayered_equiv (D R a l : ℕ) : NetEquiv (mergerLayered D R a l).net (runMerger D R a l) := by
  unfold mergerLayered runMerger ComparatorNetwork.place
  rw [Layered.net_restrict]
  refine NetEquiv.restrictWires (((runsLayered a l).place_equiv _).trans ?_) _ _
  exact untangle_cequiv slotRow_injective (xorNet_runsMasks_equiv a l)

end Uniform

end
