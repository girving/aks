module
/-
  # The Number of Layers of the Uniform Sorting Network

  `allLayered_length_le`: the layered sorting network `allLayered P n` has at most
  `2095 ⌈log₂ n⌉` layers, the depth bound of `network n` (`network_depth_le`). The layered
  schedule wastes no layers: each bag-tree stage has at most `903` layers
  (`BagStage.stageLayered_length_le`), the finishing sort `6`, and the count is the one
  `numStages_mul_add_le` bounds for the depth. Below `1024` wires, bitonic sort has
  `tri ⌈log₂ n⌉ ≤ 55` layers.
-/

public import AKS.Uniform.SeiferasAll
public import AKS.Uniform.LayerCount

@[expose] public section

namespace Uniform

namespace Core

variable (P : NextPrimeProg)

theorem stageDepth_seiferas : stageDepth seiferasParams = LPS.sepCfg.depth := rfl

theorem coreStage_length_le (i : PowIdx) {s : ℕ} (hs : s < numT i) :
    (coreStage P i s).layers.length ≤ LPS.sepCfg.depth := by
  rw [coreStage_eq P i hs.le]
  exact BagStage.stageLayered_length_le P _ i.2 hs.le

/-- Seiferas's layered network on `2^k` wires has at most `2095 k` layers. -/
theorem coreLayered_length_le (i : PowIdx) : (coreLayered P i).layers.length ≤ 2095 * i.1 := by
  rw [coreLayered, Layered.length_append, Layered.length_iter, finishLayered_length]
  have h := sum_map_le_length_mul (List.range (numT i)) (fun s ↦ (coreStage P i s).layers.length)
    LPS.sepCfg.depth fun s hs ↦ coreStage_length_le P i (List.mem_range.mp hs)
  rw [List.length_range] at h
  have hd := numStages_mul_add_le seiferasParams i.1 i.2 seiferasParams_stageDepth
  rw [stageDepth_seiferas, seiferasParams_depth_eq] at hd
  exact (Nat.add_le_add_right h 6).trans hd

theorem bigLayered_length_le (n : BigIdx) :
    (bigLayered P n).layers.length ≤ 2095 * Nat.clog 2 n.1 := by
  unfold bigLayered Layered.restrict
  rw [List.length_map]
  exact coreLayered_length_le P (toPow n)

theorem smallLayered_length_le (n : {n : ℕ // ¬1024 ≤ n}) :
    (smallLayered n).layers.length ≤ 2095 * Nat.clog 2 n.1 := by
  rw [smallLayered, Layered.length_restrict, bitonicLayered_length]
  have hc : Nat.clog 2 n.1 ≤ 10 := Nat.clog_le_of_le_pow (by have := n.2; omega)
  exact (Nat.div_le_self _ _).trans (by rw [Nat.mul_comm 2095]; exact Nat.mul_le_mul_left _ (by omega))

/-- The layered sorting network on `n` wires has at most `2095 ⌈log₂ n⌉` layers. -/
theorem allLayered_length_le (n : ℕ) : (allLayered P n).layers.length ≤ 2095 * Nat.clog 2 n := by
  unfold allLayered iteNet
  by_cases h : 1024 ≤ n
  · rw [dite_eq_left h]; exact bigLayered_length_le P ⟨n, h⟩
  · rw [dite_eq_right h]; exact smallLayered_length_le ⟨n, h⟩

end Core

end Uniform

end
