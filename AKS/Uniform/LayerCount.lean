module
/-
  # Layer Counts of the Separators and the Bag-Tree Stages

  The layered schedules waste no layers on padding beyond the separators' own depth bound:
  `sepLayered` has exactly `tri c + ∑ (l t · a t + tri (l t))` layers, so the fitted block
  separator has exactly `C.depth` layers (`fitLayered_length`), and the bitonic branch, used only
  below the size threshold, at most that many (`sepAllLayered_length_le`). A bag-tree stage pads
  every bag to the deepest level's separator, so it has at most `LPS.sepCfg.depth = 903` layers
  (`stageLayered_length_le`), the bound `stage_depth_le` (`AKS/Bags/Depth.lean`) gives its depth.
-/

public import AKS.Uniform.BagStageSpec

@[expose] public section

namespace Uniform

/-! **Combinators** -/

theorem Layered.length_append {n : ℕ} (L₁ L₂ : Layered n) :
    (L₁.append L₂).layers.length = L₁.layers.length + L₂.layers.length := by
  simp [Layered.append]

theorem Layered.length_restrict {m : ℕ} (L : Layered m) (n : ℕ) (h : n ≤ m) :
    (L.restrict n h).layers.length = L.layers.length := by
  simp [Layered.restrict]

theorem Parts.length_union {n : ℕ} {size : ℕ → ℕ} (P : Parts n size)
    (L : (j : ℕ) → Layered (size j)) (D : ℕ) : (P.union L D).layers.length = D := by
  simp [Parts.union]

theorem tri_add (a l : ℕ) : tri (a + l) = tri a + (l * a + tri l) := by
  induction l with
  | zero => simp [tri]
  | succ l ih =>
    rw [← Nat.add_assoc, tri_succ, ih, tri_succ, Nat.succ_mul]
    omega

/-! **Separators** -/

open LPS LPS.SepCfg

theorem sepLayered_length (P : Primes) (c : ℕ) (a l : ℕ → ℕ) (hl : ∀ t, P.p t + 1 ≤ 2 ^ l t) :
    ∀ T (i : SepParams P c a), (sepLayered P c a l hl T i).layers.length =
      tri c + ∑ t ∈ Finset.range T, (l t * a t + tri (l t))
  | 0, i => Parts.length_union _ _ _
  | T + 1, i => by
    rw [sepLayered, Layered.length_append, sepLayered_length P c a l hl T i,
      Finset.sum_range_succ]
    show _ + (Parts.union _ _ (tri (a T + l T) - tri (a T))).layers.length = _
    rw [Parts.length_union, tri_add]
    omega

variable (C : SepCfg)

theorem fitLayered_length (j : {i // sepSel C i}) : (fitLayered C j).layers.length = C.depth := by
  rw [fitLayered, Layered.length_window, sepLayered_length]
  rfl

theorem bitLayered_length (j : {i // ¬sepSel C i}) :
    (bitLayered C j).layers.length = tri (Nat.clog 2 (2 * j.1.m)) := by
  rw [bitLayered, Layered.length_restrict, bitonicLayered_length]

/-- The separator has at most `C.depth` layers wherever, above the size threshold, `γₑ = a / b`
    is at least `γmin`. -/
theorem sepAllLayered_length_le (i : SelIdx)
    (hγ : C.X₀ * C.H ≤ i.m → C.γmin.num.toNat * i.b ≤ C.γmin.den * i.a) :
    (sepAllLayered C i).layers.length ≤ C.depth := by
  unfold sepAllLayered iteNet
  by_cases hs : sepSel C i
  · rw [dite_eq_left hs, fitLayered_length]
  · rw [dite_eq_right hs, bitLayered_length]
    have hm : i.m < C.X₀ * C.H := by
      by_contra h
      exact hs ⟨by omega, hγ (by omega)⟩
    have hk : Nat.clog 2 (2 * i.m) ≤ C.cb := Nat.clog_le_of_le_pow (by have := C.hcb; omega)
    exact (Nat.div_le_div_right (Nat.mul_le_mul hk (Nat.succ_le_succ hk))).trans C.hcD

/-! **Bag-tree stages** -/

namespace BagStage

theorem sepCfg_γmin : LPS.sepCfg.γmin.num.toNat = 1 ∧ LPS.sepCfg.γmin.den = 202 := by
  decide +kernel

/-- Every bag fits its capacity, so its `γₑ` is at least `γmin = γ`. -/
theorem selL_gamma {k t : ℕ} (hk : 10 ≤ k) (ht : t ≤ numStages seiferasParams k) (l : ℕ) :
    LPS.sepCfg.γmin.num.toNat * (selL k t l).b ≤ LPS.sepCfg.γmin.den * (selL k t l).a := by
  rw [sepCfg_γmin.1, sepCfg_γmin.2]
  have h := bagCard_le_capacity seiferasParams k hk t (numStages_hfl seiferasParams k hk t ht) l
  rw [capacity_seiferas, le_div_iff₀ (by exact_mod_cast capDen_pos t l)] at h
  have h' : bagCard seiferasParams k t l * capDen t l ≤ capNum k t l := by exact_mod_cast h
  have h2 : 2 * (bagCard seiferasParams k t l / 2) * capDen t l ≤ capNum k t l :=
    (Nat.mul_le_mul_right _ (Nat.mul_div_le _ 2)).trans h'
  show 1 * (202 * capDen t l * (2 * (bagCard seiferasParams k t l / 2))) ≤ 202 * capNum k t l
  nlinarith

variable (P : NextPrimeProg)

theorem dmax_le (f : ℕ → ℕ) {B : ℕ} : ∀ n, (∀ l < n, f l ≤ B) → dmax f n ≤ B
  | 0, _ => Nat.zero_le _
  | n + 1, h => max_le (dmax_le f n fun l hl ↦ h l (by omega)) (h n (by omega))

/-- A stage of the bag tree has at most `903` layers. -/
theorem stageLayered_length_le (i : StageIdx) (hk : 10 ≤ i.k)
    (ht : i.t ≤ numStages seiferasParams i.k) :
    (stageLayered P i).layers.length ≤ LPS.sepCfg.depth := by
  show (Parts.union _ _ ((stageSpec P).D i)).layers.length ≤ _
  rw [Parts.length_union]
  refine dmax_le _ _ fun l _ ↦ ?_
  show (sepF P).depthProg.eval (selL i.k i.t l).enc ≤ _
  rw [(sepF P).depth_eval]
  exact sepAllLayered_length_le _ _ fun _ ↦ selL_gamma hk ht l

end BagStage

end Uniform

end
