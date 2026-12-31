module
/-
  # The Block Sorter as a Uniform Family

  `sorterFamily`: the block sorter `blockSorter R c hR` (`AKS/Halver/BlockMerge.lean`), bitonic
  sort on `2^c` wires cut down to `R`, as a uniform family indexed by `SorterParams`, with
  parameters `[2^c, R]`; `sorterFamily_equiv`: its networks are `blockSorter R c hR` up to
  swapping comparators on disjoint wires.
-/
public import AKS.Uniform.BitonicFamily
public import AKS.Uniform.Extend
public import AKS.Halver.BlockMerge

@[expose] public section

namespace Uniform

/-- Bitonic sort on `2^c` wires as a uniform family indexed by `c`, with parameter `2^c`. -/
def bitonicPowFamily :
    Family (fun c ↦ 2 ^ c) (fun c ↦ bitonicLayered c) (fun c ↦ [2 ^ c]) where
  partnerProg := bitonicPartnerProg
  depthProg := bitonicDepthProg
  c := 800
  d := 3
  partner_eval c w τ := by
    show bitonicPartnerProg.eval [2 ^ c, w.val, τ] = _
    rw [bitonicPartnerProg_eval, ← clog_two_eq_size, Nat.clog_pow _ _ (by norm_num)]
    exact bitonicPartnerVal_eq _ w τ
  depth_eval c := by
    rw [bitonicDepthProg_eval, bitonicLayered_length, ← clog_two_eq_size,
      Nat.clog_pow _ _ (by norm_num)]
  partner_cost c w τ := by
    have h := bitonicPartnerProg_cost' (2 ^ c) w τ (by rw [Nat.clog_pow _ _ (by norm_num)]; exact w.isLt)
    rwa [Nat.clog_pow _ _ (by norm_num)] at h
  depth_cost c := by
    have h := bitonicDepthProg_cost (2 ^ c)
    rwa [Nat.clog_pow _ _ (by norm_num)] at h

/-- Parameters of a block sorter: `R ≤ 2^c` rows. -/
structure SorterParams where
  R : ℕ
  c : ℕ
  hR : R ≤ 2 ^ c

/-- The block sorter as a uniform family, with parameters `[2^c, R]`. -/
def sorterFamily :
    Family (fun p : SorterParams ↦ p.R) (fun p ↦ (bitonicLayered p.c).restrict p.R p.hR)
      (fun p ↦ [2 ^ p.c] ++ [p.R]) :=
  ((bitonicPowFamily.comap SorterParams.c).extend (fun p ↦ [p.R]) 1 1 (fun _ ↦ rfl)
    (fun _ ↦ rfl)).restrict (fun p ↦ p.R) (fun p ↦ p.hR)
    (fun p ↦ Nat.size_le_size (le_maxIn (by simp)) |>.trans (Nat.le_succ _)) 2 (fun _ ↦ rfl)
    (.set 0 (.reg 1)) (fun _ ↦ rfl) 2 0 (fun p ↦ by
      show ((Prog.set 0 (.reg 1)).run _).2 ≤ _
      simp [Prog.run_set, Expr.cost])

/-- The family's networks are the block sorters, up to swapping comparators on disjoint
    wires. -/
theorem sorterFamily_equiv (p : SorterParams) :
    NetEquiv ((bitonicLayered p.c).restrict p.R p.hR).net (blockSorter p.R p.c p.hR) := by
  rw [Layered.net_restrict]
  exact NetEquiv.restrictWires (xorNet_sortMasks_equiv _) _ _

end Uniform

end
