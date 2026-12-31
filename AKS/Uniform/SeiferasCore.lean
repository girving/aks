module
/-
  # Seiferas's Network on `2^k` Wires as a Uniform Family

  `coreFamily P`: `seiferasNetwork seiferasParams k` for `k ≥ 10`, as a uniform family with
  parameters `[k]`, given a next-prime program `P`. The bag-tree stages (`stageFamily P`,
  `BagStageSpec.lean`) are iterated `numStages seiferasParams k` times (`Family.iter`, with the
  count from `numStagesProg`), then the finishing sort (`finishFamily`) is appended.
  `coreLayered_equiv`: the network equals `seiferasNetwork seiferasParams k` up to swapping
  comparators on disjoint wires.
-/

public import AKS.Uniform.BagStageSpec
public import AKS.Uniform.IterFamily
public import AKS.Uniform.FinishSeiferas
public import AKS.Uniform.BagStagesCost
public import AKS.Uniform.BagPlaceCorrect

@[expose] public section

namespace Uniform

/-- A uniform family moved to networks equal to its own. -/
def Family.congrN {ι : Type*} {wires : ι → ℕ} {N N' : (i : ι) → Layered (wires i)}
    {enc : ι → List ℕ} (F : Family wires N enc) (h : ∀ i, N i = N' i) : Family wires N' enc where
  partnerProg := F.partnerProg
  depthProg := F.depthProg
  c := F.c
  d := F.d
  partner_eval i w τ := by rw [← h i]; exact F.partner_eval i w τ
  depth_eval i := by rw [← h i]; exact F.depth_eval i
  partner_cost := F.partner_cost
  depth_cost := F.depth_cost

namespace Core

open BagStage BagPlace

/-- The exponents `k ≥ 10`, where the bag tree is used. -/
abbrev PowIdx := {k : ℕ // 10 ≤ k}

/-- The number of bag-tree stages on `2^k` wires. -/
abbrev numT (i : PowIdx) : ℕ := numStages seiferasParams i.1

variable (P : NextPrimeProg)

/-- The stage index of stage `s ≤ numStages` on `2^k` wires. -/
def stageIdx (i : PowIdx) (s : ℕ) (h : s ≤ numT i) : BagStage.StageIdx :=
  ⟨i.1, s, h.trans (numStages_le i.1), placeCorrect_seiferas i.2 h⟩

/-- Stage `s` of the bag tree on `2^k` wires; empty past the last stage. -/
def coreStage (i : PowIdx) (s : ℕ) : Layered (2 ^ i.1) :=
  if h : s ≤ numT i then stageLayered P (stageIdx i s h) else ⟨[]⟩

theorem coreStage_eq (i : PowIdx) {s : ℕ} (h : s ≤ numT i) :
    coreStage P i s = stageLayered P (stageIdx i s h) := by
  unfold coreStage
  exact dite_eq_left h

/-- The stages `s < numStages` as a stage family with parameters `[k, s]`. -/
def stageF : StageFamily (fun i : PowIdx ↦ 2 ^ i.1) (coreStage P) (fun i ↦ [i.1]) numT :=
  ((stageFamily P).comap fun p : Uniform.StageIdx numT ↦ stageIdx p.1.1 p.1.2 p.2.le).congrN
    fun p ↦ (coreStage_eq P p.1.1 p.2.le).symm

theorem k_succ_le_size (k : ℕ) : k + 1 ≤ (maxIn (2 ^ k :: [k])).size := by
  rw [← Nat.size_pow]; exact size_le_maxIn (by simp)

theorem numT_le (i : PowIdx) : numT i ≤ 3 * ((maxIn (2 ^ i.1 :: [i.1])).size + 1) ^ 1 := by
  have := numStages_le i.1
  have := k_succ_le_size i.1
  show numStages seiferasParams i.1 ≤ _
  rw [pow_one]; omega

theorem numStagesProg_cost_le (i : PowIdx) :
    numStagesProg.cost [i.1] ≤ 10 ^ 14 * ((maxIn (2 ^ i.1 :: [i.1])).size + 1) ^ 4 :=
  (numStagesProg_cost_poly i.1).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left ((k_succ_le_size i.1).trans (Nat.le_succ _)) 4))

/-- The bag-tree stages, run one after the other. -/
def itersF : Family (fun i : PowIdx ↦ 2 ^ i.1) (fun i ↦ Layered.iter (coreStage P i) (numT i))
    (fun i ↦ [i.1]) :=
  (stageF P).iter numT_le numStagesProg (10 ^ 14) 4 1 (fun i ↦ numStagesProg_eval i.1)
    numStagesProg_cost_le (fun _ ↦ rfl)

/-- Seiferas's network on `2^k` wires: the stages, then the finishing sort. -/
def coreLayered (i : PowIdx) : Layered (2 ^ i.1) :=
  (Layered.iter (coreStage P i) (numT i)).append (finishLayered i.1)

/-- Seiferas's network on `2^k` wires, `k ≥ 10`, as a uniform family with parameters `[k]`. -/
def coreFamily : Family (fun i : PowIdx ↦ 2 ^ i.1) (coreLayered P) (fun i ↦ [i.1]) :=
  (itersF P).append (finishFamily.comap Subtype.val) 1 (fun _ ↦ rfl)

/-- The stages are equivalent to the `stages` of the bag tree. -/
theorem iter_equiv (i : PowIdx) :
    NetEquiv (Layered.iter (coreStage P i) (numT i)).net (stages seiferasParams i.1 (numT i)).net :=
  Layered.iter_equiv_build _ (stages seiferasParams i.1) (fun t pl ↦ _root_.stage seiferasParams pl t)
    rfl (fun _ ↦ rfl) _ fun t ht ↦ by
      rw [coreStage_eq P i ht.le]
      exact stageFamily_equiv P _

/-- The family's network is `seiferasNetwork seiferasParams k`, up to swapping comparators on
    disjoint wires. -/
theorem coreLayered_equiv (i : PowIdx) :
    NetEquiv (coreLayered P i).net (seiferasNetwork seiferasParams i.1) := by
  have h := Layered.append_equiv (iter_equiv P i) (finishLayered_equiv_seiferas' i.2)
  unfold seiferasNetwork
  rw [Build.net_bind]
  exact h

end Core

end Uniform

end
