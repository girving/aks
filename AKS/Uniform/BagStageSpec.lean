module
/-
  # One Stage of the Bag Tree: the Union Spec, the Family and the Equivalence

  `stageSpec P`: the union over the bags (`UnionSpec`, `UnionFamily.lean`) of the separator
  family `sepAllFamily LPS.sepCfg P`, indexed by `StageIdx`. `stageFamily P`: stage `t` at
  `seiferasParams` on `2^k` wires as a uniform family with parameters `[k, t]`, constants
  `unionC (stageC Fc Fd) (stageE Fd) Fc Fd 2 3` and `unionD (stageE Fd) Fd` for `Fc`, `Fd` the
  separator family's. `stageFamily_equiv`: its network is the comparators of
  `stage seiferasParams` after `t` stages, up to swapping comparators on disjoint wires.
-/

public import AKS.Uniform.BagStageFamily

@[expose] public section

namespace Uniform

namespace BagStage

open BagPlace

variable (P : NextPrimeProg)

/-- The separator family the bags run. -/
abbrev sepF : Family (fun i : SelIdx ↦ 2 * i.m) (sepAllLayered LPS.sepCfg) SelIdx.enc :=
  sepAllFamily LPS.sepCfg P

/-- The separator family's depth program at each level's inputs. -/
theorem sepF_depth_le {k t : ℕ} (ht : t ≤ 3 * k + 3) :
    ∀ l ≤ k, (sepF P).depthProg.cost (selL k t l).enc ≤ stageGc (sepF P).c (sepF P).d k := by
  intro l hl
  refine ((sepF P).depth_cost (selL k t l)).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (size_maxIn_le ?_) 1) _))
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Nat.size_le.mpr (selL_lt ht hl).1
  · exact selL_size ht hl x hx

/-- The union over the bags of stage `t`, at `seiferasParams` on `2^k` wires. -/
def stageSpec : UnionSpec (fun i : StageIdx ↦ 2 ^ i.k) (fun i ↦ [i.k, i.t])
    (fun i : SelIdx ↦ 2 * i.m) SelIdx.enc where
  q i j := selOf i.k i.t j
  parts i := stageParts i.k i.t
  D i := dmax (lvlDepth (sepF P).depthProg i.k i.t) (i.k + 1)
  k := 2
  k' := 3
  hk _ := rfl
  hk' _ := rfl
  partP := partP
  posP := posP
  encP := encP
  embP := embP
  depthP := depthP (sepF P).depthProg
  c := stageC (sepF P).c (sepF P).d
  d := stageE (sepF P).d
  part_eval i w := by
    have h := partP_eval i.hP w
    have e : (stageParts i.k i.t).locate w = locate i.k i.t w := rfl
    rw [e]
    cases hl : locate i.k i.t w with
    | none => rw [hl] at h; exact h
    | some x => rw [hl] at h; exact h
  pos_eval i w x hx := posP_eval i.hP w x hx
  enc_eval i j hj r hr := encP_eval hj hr
  emb_eval i j a hj := embP_eval i.hP hj a
  depth_eval i := depthP_eval _ i.k i.t []
  cost_le Q hQ i xs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl
    · exact partP_cost i.ht
    · exact posP_cost i.ht
    · exact encP_cost i.ht
    · exact embP_cost i.ht
    · exact depthP_cost i.ht (sepF_depth_le P i.ht)

/-- Every bag's separator runs within the union's depth. -/
theorem stageSpec_hD (i : StageIdx) (j : ℕ) (hj : j < ((stageSpec P).parts i).count) :
    (sepAllLayered LPS.sepCfg ((stageSpec P).q i j)).layers.length ≤ (stageSpec P).D i := by
  have hj' : j < count i.k := hj
  show (sepAllLayered LPS.sepCfg (selOf i.k i.t j)).layers.length ≤
    dmax (lvlDepth (sepF P).depthProg i.k i.t) (i.k + 1)
  rw [← (sepF P).depth_eval, selOf_eq, bagOf_l hj']
  exact le_dmax (lvlDepth (sepF P).depthProg i.k i.t) (Nat.lt_succ_of_le (lvlOf_le hj'))

/-- Stage `t` of the bag tree as a layered network. -/
def stageLayered (i : StageIdx) : Layered (2 ^ i.k) :=
  (stageSpec P).net (N' := sepAllLayered LPS.sepCfg) i

/-- Stage `t` of the bag tree at `seiferasParams`, as a uniform family with parameters
    `[k, t]`. -/
def stageFamily : Family (fun i : StageIdx ↦ 2 ^ i.k) (stageLayered P) (fun i ↦ [i.k, i.t]) :=
  (stageSpec P).family (sepF P) (stageSpec_hD P)

/-- The family's network is the comparators stage `t` emits, up to swapping comparators on
    disjoint wires. -/
theorem stageFamily_equiv (i : StageIdx) :
    NetEquiv (stageLayered P i).net
      (_root_.stage seiferasParams (stages seiferasParams i.k i.t).value i.t).net :=
  stageParts_union_equiv i.k i.t _ (fun j ↦ sepAllLayered LPS.sepCfg (selOf i.k i.t j))
    (fun j hj ↦ stageSpec_hD P i j hj) (fun j _ ↦ sel_equiv i.k i.t j)

end BagStage

end Uniform

end
