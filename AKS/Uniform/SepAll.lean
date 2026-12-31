module
/-
  # Block Separators at Every Size as a Uniform Family

  `sepAllFamily C P`: the separators `LPS.SepCfg.net γₑ m` (`AKS/Separator/BlockFamily.lean`)
  as a uniform family, given a next-prime program `P`. Indexed by `SelIdx` (`m, a, b` with
  `γₑ = a / b`), with parameters `[m, a, b]`, on `2 m` wires. It chooses (`Family.ite`) by the
  selector `sepSelProg C` between
  - the fitted network: `sepFamily` at `q = fitQ m`, `R = fitR m` (computed from `[m, a, b]` by
    `Family.recode`), cut to the window `[fitLo m, fitLo m + 2 m)` (`Family.window`);
  - a bitonic sort on `2 m` wires (`bitonicUniform`).

  `sepAllFamily_equiv`: for every `γₑ` that is `a / b` with `0 < b` (needed only above the size
  threshold), the family's network is `C.net γₑ m` up to swapping comparators on disjoint wires.
-/

public import AKS.Uniform.Ite
public import AKS.Uniform.SepFamily
public import AKS.Uniform.SepFitCost
public import AKS.Uniform.WindowFamily
public import AKS.Uniform.BitonicFamily

@[expose] public section

namespace Uniform

open LPS LPS.SepCfg

/-! **Windows of equivalent networks** -/

theorem NetEquiv.window {M n : ℕ} {a b : ComparatorNetwork M} (h : NetEquiv a b) (lo : ℕ) :
    NetEquiv (a.window lo n) (b.window lo n) := by
  refine CEquiv.filterMap _ (fun c c' d d' hd hd' hcc ho ↦ hcc ?_) h
  obtain ⟨h1, h2, h3, h4⟩ := windowFilter_some hd
  obtain ⟨h5, h6, h7, h8⟩ := windowFilter_some hd'
  have hc := Fin.lt_def.mp c.h
  have hc' := Fin.lt_def.mp c'.h
  unfold Comparator.overlaps at ho ⊢
  simp only [Fin.ext_iff, h3, h4, h7, h8] at ho
  rcases ho with ho | ho | ho | ho
  · exact Or.inl (Fin.ext (by omega))
  · exact Or.inr (Or.inl (Fin.ext (by omega)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext (by omega))))

/-! **Small programs on `[m, …]`** -/

/-- `p` on `[m]`, for `m` in register `0`. -/
def onM (p : Prog) : Prog := .call p [.reg 0] 0

theorem onM_eval (p : Prog) (m : ℕ) (rest : List ℕ) : (onM p).eval (m :: rest) = p.eval [m] := by
  show ((Prog.call p [.reg 0] 0).run _).1 0 = _
  rw [Prog.run_call']
  dsimp only
  rw [Function.update_self]
  rfl

theorem onM_cost (p : Prog) (m : ℕ) (rest : List ℕ) :
    (onM p).cost (m :: rest) = p.cost [m] + 2 := by
  show ((Prog.call p [.reg 0] 0).run _).2 = _
  rw [Prog.run_call']
  rfl

theorem onM_cost_le {p : Prog} {c d : ℕ} (h : CostLe p (fun xs ↦ ∃ m, xs = [m]) c d) {m : ℕ}
    {rest xs : List ℕ} (hm : m ∈ xs) :
    (onM p).cost (m :: rest) ≤ (c + 2) * ((maxIn xs).size + 1) ^ d := by
  rw [onM_cost]
  have h1 := h [m] ⟨m, rfl⟩
  have hmax : maxIn [m] = m := by simp [maxIn]
  rw [hmax] at h1
  have h3 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (size_le_maxIn hm) 1) d)
  have h4 : 1 ≤ ((maxIn xs).size + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  rw [Nat.add_mul]
  omega

/-- `2 m` for `m` in register `0`. -/
def twoMProg : Prog := .set 0 twoM

theorem twoMProg_eval (m : ℕ) (rest : List ℕ) : twoMProg.eval (m :: rest) = 2 * m := by
  simp only [Prog.eval, twoMProg, Prog.run_set, Function.update_self, twoM, Expr.val]
  show m + m = 2 * m
  omega

theorem twoMProg_cost_le {m : ℕ} {rest xs : List ℕ} (hm : m ∈ xs) :
    twoMProg.cost (m :: rest) ≤ 4 * ((maxIn xs).size + 1) ^ 1 := by
  have h := size_le_maxIn hm
  rw [pow_one]
  show ((Prog.set 0 twoM).run _).2 ≤ _
  rw [Prog.run_set]
  show 1 + 1 + (m.size + m.size + 1) + 1 ≤ _
  omega

/-! **The index** -/

/-- The index of `sepAllFamily`: a size `m` and a fraction `γₑ = a / b`. -/
structure SelIdx where
  m : ℕ
  a : ℕ
  b : ℕ

/-- The parameters `[m, a, b]`. -/
def SelIdx.enc (i : SelIdx) : List ℕ := [i.m, i.a, i.b]

theorem SelIdx.m_mem (i : SelIdx) (x : ℕ) : i.m ∈ x :: i.enc := by simp [SelIdx.enc]

variable (C : SepCfg) (P : NextPrimeProg)

/-- The selector's condition: `X₀ H ≤ m` and `γmin ≤ a / b` (for `0 < b`). -/
def sepSel (i : SelIdx) : Prop := C.X₀ * C.H ≤ i.m ∧ C.γmin.num.toNat * i.b ≤ C.γmin.den * i.a

instance : DecidablePred (sepSel C) := fun _ ↦ instDecidableAnd

/-! **The fitted branch** -/

/-- The fitted network's `SepParams`: `q = fitQ m`, `R = fitR m`. -/
def fitParams (j : {i // sepSel C i}) : SepParams C.P C.c C.a where
  q := fitQ j.1.m j.2.1
  R := fitR j.1.m j.2.1
  prime := ⟨(fitQ_spec _ _).1⟩
  h5 := (PrimeGap.nextPrime_spec _ (C.hX₀.trans (le_div_H j.2.1))).2.1
  hpq := fitQ_ne _ _
  hR := fitR_le_pow _ _
  ha t := (fitR_le _ _).trans (C.ha t)

theorem fitParams_hn (j : {i // sepSel C i}) :
    fitLo j.1.m j.2.1 + 2 * j.1.m ≤ (fitParams C j).R * ((fitParams C j).q + 1) := by
  have := fitLo_add j.1.m j.2.1
  show _ ≤ fitR j.1.m j.2.1 * (fitQ j.1.m j.2.1 + 1)
  omega

/-- The fitted network as a layered network: rounds of `sepFamily`, cut to the window. -/
def fitLayered (j : {i // sepSel C i}) : Layered (2 * j.1.m) :=
  (sepLayered C.P C.c C.a C.l C.hl C.T (fitParams C j)).window (fitLo j.1.m j.2.1) (2 * j.1.m)
    (fitParams_hn C j)

/-- `sepFamily` at the fitted parameters, with parameters `[m, a, b]`. -/
def fitInner :
    Family (fun j : {i // sepSel C i} ↦ (fitParams C j).R * ((fitParams C j).q + 1))
      (fun j ↦ sepLayered C.P C.c C.a C.l C.hl C.T (fitParams C j)) (fun j ↦ j.1.enc) :=
  ((sepFamily C.P C.c C.a C.l C.hl C.T).comap (fitParams C)).recode 3 (fun j ↦ j.1.enc)
    (fun _ ↦ rfl) [onM (fitQProg P.prog C.H), onM (fitRProg P.prog C.H)]
    (fun j ↦ by
      simp only [List.map_cons, List.map_nil, SelIdx.enc, onM_eval, fitQProg_eval P j.2.1,
        fitRProg_eval P j.2.1]
      rfl)
    (fitC P C.H + 2) (max P.d 2)
    (fun p hp j ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact onM_cost_le (fitQProg_costLe P C.H) (SelIdx.m_mem _ _)
      · exact onM_cost_le (fitRProg_costLe P C.H) (SelIdx.m_mem _ _))
    (fun j x hx ↦ by
      have hm : j.1.m.size ≤ _ := size_le_maxIn (SelIdx.m_mem j.1
        ((fitParams C j).R * ((fitParams C j).q + 1)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (size_fitQ_le j.2.1).trans (by omega)
      · exact (size_fitR_le j.2.1).trans (by omega))

theorem fit_wires_size (j : {i // sepSel C i}) :
    ((fitParams C j).R * ((fitParams C j).q + 1)).size ≤
      (maxIn (2 * j.1.m :: j.1.enc)).size + 1 := by
  have hb := (fitR_bounds j.1.m j.2.1).2
  have hq := fitQ_lt j.2.1
  have h : (fitParams C j).R * ((fitParams C j).q + 1) ≤ 2 * (2 * j.1.m) := by
    show fitR j.1.m j.2.1 * (fitQ j.1.m j.2.1 + 1) ≤ _
    omega
  exact (size_le_succ_of_le h).trans
    (Nat.add_le_add_right (size_le_maxIn (List.mem_cons_self)) 1)

/-- The fitted branch as a uniform family. -/
def fitFamily :
    Family (fun j : {i // sepSel C i} ↦ 2 * j.1.m) (fitLayered C) (fun j ↦ j.1.enc) :=
  (fitInner C P).window (fun j ↦ fitLo j.1.m j.2.1) (fun j ↦ 2 * j.1.m) (fitParams_hn C)
    (fit_wires_size C) 3 (fun _ ↦ rfl) (onM (fitLoProg P.prog C.H))
    (fun j ↦ by simp only [SelIdx.enc, onM_eval, fitLoProg_eval P j.2.1])
    (fitC P C.H + 2) (max P.d 2)
    (fun j ↦ onM_cost_le (fitLoProg_costLe P C.H) (SelIdx.m_mem _ _))
    twoMProg (fun j ↦ twoMProg_eval _ _) 4 1 (fun j ↦ twoMProg_cost_le (SelIdx.m_mem _ _))

/-! **The bitonic branch** -/

/-- Bitonic sort on `2 m` wires as a layered network. -/
def bitLayered (j : {i // ¬sepSel C i}) : Layered (2 * j.1.m) :=
  (bitonicLayered (Nat.clog 2 (2 * j.1.m))).restrict (2 * j.1.m) (bitonic_le_wires _)

/-- The bitonic branch as a uniform family. -/
def bitFamily :
    Family (fun j : {i // ¬sepSel C i} ↦ 2 * j.1.m) (bitLayered C) (fun j ↦ j.1.enc) :=
  (bitonicUniform.comap fun j : {i // ¬sepSel C i} ↦ 2 * j.1.m).recode 3 (fun j ↦ j.1.enc)
    (fun _ ↦ rfl) [twoMProg]
    (fun j ↦ by simp only [List.map_cons, List.map_nil, SelIdx.enc, twoMProg_eval])
    4 1
    (fun p hp j ↦ by
      rw [List.mem_singleton.mp hp]
      exact twoMProg_cost_le (SelIdx.m_mem _ _))
    (fun j x hx ↦ by
      rw [List.mem_singleton.mp hx]
      exact (size_le_maxIn List.mem_cons_self).trans (Nat.le_succ _))

/-! **The family** -/

/-- The family's network: the fitted network where the selector holds, else bitonic sort. -/
def sepAllLayered (i : SelIdx) : Layered (2 * i.m) :=
  iteNet (wires := fun i : SelIdx ↦ 2 * i.m) (sepSel C) (fitLayered C) (bitLayered C) i

/-- `C.net (a / b) m` as a uniform family, indexed by `SelIdx` with parameters `[m, a, b]`. -/
def sepAllFamily :
    Family (fun i : SelIdx ↦ 2 * i.m) (sepAllLayered C) SelIdx.enc :=
  Family.ite (wires := fun i : SelIdx ↦ 2 * i.m) (enc := SelIdx.enc) (sepSel C)
    (fitFamily C P) (bitFamily C) 3 (fun _ ↦ rfl) (sepSelProg C)
    (fun i ↦ by rw [SelIdx.enc, sepSelProg_eval_raw]; rfl) (selC C) 2
    (fun i ↦ (sepSelProg_costLe C _ trivial).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (size_maxIn_mono fun x hx ↦ List.mem_cons_of_mem _ hx) 1) _)))

/-- The family's network is `C.net γₑ m`, for every `γₑ = a / b` with `0 < b` (needed only
    above the size threshold), up to swapping comparators on disjoint wires. -/
theorem sepAllFamily_equiv (i : SelIdx) {γₑ : ℚ}
    (hγ : C.X₀ * C.H ≤ i.m → 0 < i.b ∧ γₑ = i.a / i.b) :
    NetEquiv (sepAllLayered C i).net (C.net γₑ i.m) := by
  rcases net_of_sel (C := C) hγ with ⟨h1, hm, hn⟩ | ⟨h0, hn⟩
  · have hs : sepSel C i := by
      rw [sepSelProg_eval_raw] at h1
      unfold sepSel
      split_ifs at h1 with h
      exact h
    unfold sepAllLayered iteNet
    rw [dite_eq_left hs, hn, fitLayered, Layered.net_window]
    exact NetEquiv.window (sepFamily_equiv C.P C.c C.a C.l C.hl C.T (fitParams C ⟨i, hs⟩)) _
  · have hs : ¬sepSel C i := by
      rw [sepSelProg_eval_raw] at h0
      unfold sepSel
      split_ifs at h0 with h
      exact h
    unfold sepAllLayered iteNet
    rw [dite_eq_right hs, hn]
    exact bitonicUniform_equiv (2 * i.m)

end Uniform

end
