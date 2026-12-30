module
/-
  # Block Separators at Every Size

  `LPS.SepCfg.nets`: separators for every effective fraction `γₑ ≥ γmin` and every even size, from
  one LPS configuration. The network is the size-fitted LPS halver `FitCfg.fitHalver` itself; only
  the proof changes (`LPS.halver_window_isSeparator`). Below `γmin`, and at small sizes, it sorts.

  Key results:
  - `LPS.SepCfg.fitHalver_isSeparator`
  - `LPS.SepCfg.nets : SepNets γmin ε`
-/

public import AKS.Halver.LPSFamily
public import AKS.Separator.LPSSep
public import AKS.Separator.Nets
public import AKS.Misc.Floor

@[expose] public section

open Finset

namespace LPS

/-- An LPS configuration whose block network is a separator for fractions `γ ≥ γmin`: the mixing
    condition at the worst run length `Jlo`, with `h` pad rows, one row of rounding, and block
    threshold `γmin (1 - 1 / Jlo)`. -/
structure SepCfg extends FitCfg where
  γmin : ℚ
  hγmin : 0 < γmin
  hγmin2 : γmin ≤ 1 / 2
  hsep : (1 - γmin * (1 - 1 / Jlo)) * (4 * p / (p + 1) ^ 2 : ℚ) ^ T +
    2 * ε * T * (p + 2) / ((p + 1) * Jlo) + 4 * ε * ((p + 1) / 2 : ℕ) / ((p + 1) * Jlo) +
    4 * ε / ((p + 1) * Jlo) ≤ 4 * ε ^ 2 * (γmin * (1 - 1 / Jlo))

namespace SepCfg

variable (C : SepCfg)

open FitCfg in
/-- The condition at any `J ≥ Jlo`, `A + 1 ≤ h` pad rows and block threshold `γb ≥ γmin (1 - 1/Jlo)`. -/
theorem cond_ok {J A : ℕ} {γb : ℚ} (hJ : C.Jlo ≤ J) (hA : A + 1 ≤ C.h)
    (hγb : C.γmin * (1 - 1 / C.Jlo) ≤ γb) :
    (1 - γb) * (4 * C.p / (C.p + 1) ^ 2 : ℚ) ^ C.T + 2 * C.ε * C.T * (C.p + 2) / ((C.p + 1) * J) +
      4 * C.ε * ((A : ℕ) + 1) / ((C.p + 1) * J) + 4 * C.ε * (1 / ((C.p + 1) * J)) ≤
        4 * C.ε ^ 2 * γb := by
  have hε := C.hε.le
  have hJ0 : (0 : ℚ) < C.Jlo := by exact_mod_cast C.hJlo
  have h : (C.Jlo : ℚ) ≤ J := by exact_mod_cast hJ
  have hA' : (A : ℚ) + 1 ≤ (C.h : ℕ) := by exact_mod_cast hA
  have hB : (0 : ℚ) ≤ (4 * C.p / (C.p + 1) ^ 2 : ℚ) ^ C.T := by positivity
  have m0 : (1 - γb) * (4 * C.p / (C.p + 1) ^ 2 : ℚ) ^ C.T ≤
      (1 - C.γmin * (1 - 1 / C.Jlo)) * (4 * C.p / (C.p + 1) ^ 2 : ℚ) ^ C.T :=
    mul_le_mul_of_nonneg_right (by linarith) hB
  have m1 : (2 * C.ε * C.T * (C.p + 2) / ((C.p + 1) * J) : ℚ) ≤
      2 * C.ε * C.T * (C.p + 2) / ((C.p + 1) * C.Jlo) := by gcongr
  have m2 : (4 * C.ε * ((A : ℕ) + 1) / ((C.p + 1) * J) : ℚ) ≤
      4 * C.ε * ((C.p + 1) / 2 : ℕ) / ((C.p + 1) * C.Jlo) := by
    gcongr
  have m3 : (4 * C.ε * (1 / ((C.p + 1) * J)) : ℚ) ≤ 4 * C.ε / ((C.p + 1) * C.Jlo) := by
    rw [mul_one_div]; gcongr
  have m4 : 4 * C.ε ^ 2 * (C.γmin * (1 - 1 / C.Jlo)) ≤ 4 * C.ε ^ 2 * γb :=
    mul_le_mul_of_nonneg_left hγb (by positivity)
  linarith [C.hsep]

open FitCfg in
/-- At every size above the threshold the fitted LPS block network is a `(γ, ε)`-separator for
    every `γmin ≤ γ ≤ 1/2`. -/
theorem fitHalver_isSeparator (m : ℕ) (hm : C.X₀ * C.colHalf ≤ m) {γ : ℚ} (hγ : C.γmin ≤ γ)
    (hγ2 : γ ≤ 1 / 2) :
    IsSeparator (FitCfg.fitHalver (C := C.toFitCfg) m hm) γ C.ε := by
  have : Fact (fitQ (C := C.toFitCfg) m hm).Prime := ⟨(fitQ_spec m hm).1⟩
  have hn := fitLo_add (C := C.toFitCfg) m hm
  have hrows := fitLo_rows (C := C.toFitCfg) m hm
  have hJ := fitJ_ge (C := C.toFitCfg) m hm
  have hJ0 := C.hJlo
  have h2h := C.two_h
  have hm0 : 0 < m := lt_of_lt_of_le (Nat.mul_pos (by have := C.hX₀; omega) C.colHalf_pos) hm
  set q := fitQ (C := C.toFitCfg) m hm
  set J := fitJ (C := C.toFitCfg) m hm
  set lo := fitLo (C := C.toFitCfg) m hm
  set M := (C.p + 1) * J * (q + 1) with hM
  have hJpos : 0 < J := by omega
  have hMpos : 0 < M := by positivity
  have hγ0 : 0 < γ := C.hγmin.trans_le hγ
  -- `2 lo < (p + 1)(q + 1)`
  have hlo : 2 * lo < (C.p + 1) * (q + 1) := by
    have e := Nat.div_add_mod lo (q + 1)
    have r := Nat.mod_lt lo (show 0 < q + 1 by omega)
    have : (q + 1) * (lo / (q + 1)) + (q + 1) ≤ (q + 1) * C.h := by
      rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ hrows
    nlinarith
  set γb : ℚ := γ * (2 * m : ℕ) / M with hγb_def
  have hMq : (0 : ℚ) < M := by exact_mod_cast hMpos
  have hγb0 : 0 < γb := by positivity
  have hγb2 : γb ≤ 1 / 2 := by
    rw [hγb_def, div_le_iff₀ hMq]
    have : ((2 * m : ℕ) : ℚ) ≤ M := by exact_mod_cast (show 2 * m ≤ M by omega)
    nlinarith
  have hγbmin : C.γmin * (1 - 1 / C.Jlo) ≤ γb := by
    have hJq : (0 : ℚ) < J := by exact_mod_cast hJpos
    have hJlo : (C.Jlo : ℚ) ≤ J := by exact_mod_cast hJ
    have hJlo0 : (0 : ℚ) < C.Jlo := by exact_mod_cast hJ0
    have h1 : 1 - 1 / (C.Jlo : ℚ) ≤ 1 - 1 / J := by
      have := one_div_le_one_div_of_le hJlo0 hJlo; linarith
    have h0 : 0 ≤ 1 - 1 / (C.Jlo : ℚ) := by
      rw [sub_nonneg, div_le_one hJlo0]; exact_mod_cast hJ0
    -- `2m / M ≥ 1 - 1/J`
    have h2 : (1 - 1 / J : ℚ) ≤ ((2 * m : ℕ) : ℚ) / M := by
      rw [le_div_iff₀ hMq]
      have e : ((2 * m : ℕ) : ℚ) = M - 2 * lo := by
        have : 2 * m = M - 2 * lo := by omega
        rw [this, Nat.cast_sub (by omega)]; push_cast; ring
      have l : (2 * lo : ℚ) ≤ (C.p + 1) * (q + 1) := by exact_mod_cast hlo.le
      rw [e, hM]; push_cast
      field_simp
      nlinarith
    calc C.γmin * (1 - 1 / C.Jlo) ≤ γ * (1 - 1 / J) :=
          mul_le_mul hγ h1 h0 hγ0.le
      _ ≤ γ * (((2 * m : ℕ) : ℚ) / M) := mul_le_mul_of_nonneg_left h2 hγ0.le
      _ = γb := by rw [hγb_def]; ring
  set F := ⌊(γ : ℝ) * ↑(2 * m)⌋₊ with hF
  have hFq : F = ⌊γ * ((2 * m : ℕ) : ℚ)⌋₊ := floor_rat_real_mul_nat γ (2 * m) hγ0.le
  have hFn : F ≤ 2 * m := by
    rw [hFq]
    refine Nat.floor_le_of_le ?_
    have : γ * ((2 * m : ℕ) : ℚ) ≤ (1 / 2) * ((2 * m : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_right hγ2 (Nat.cast_nonneg _)
    linarith [show (0 : ℚ) ≤ ((2 * m : ℕ) : ℚ) from Nat.cast_nonneg _]
  set hr := (lo + F) / (q + 1) with hhr
  have hrows' : C.h ≤ (C.p + 1) * J := by
    have : C.h ≤ C.p + 1 := by omega
    exact this.trans (Nat.le_mul_of_pos_right _ hJpos)
  refine halver_window_isSeparator C.hp C.hp4 (fitQ_spec m hm).2.1 (fitQ_ne m hm) hJpos C.hl
    (fitJ_le m hm) C.hε C.hε2 hγb0 hγb2 (σ := 1 / ((C.p + 1) * J)) (by positivity)
    (hrows.trans hrows') ?_ hn ?_ (h := hr) ?_ ?_ ?_
  · exact C.cond_ok hJ hrows hγbmin
  · have e : γb * (M : ℚ) = γ * ((2 * m : ℕ) : ℚ) := by rw [hγb_def]; field_simp
    have e' : (γb : ℝ) * ((M : ℕ) : ℝ) = (γ : ℝ) * ((2 * m : ℕ) : ℝ) := by exact_mod_cast e
    exact e'.symm.le
  · -- `(γb − σ)(p+1)J = γ 2m / (q+1) − 1 ≤ hr`
    have e : (γb - 1 / ((C.p + 1) * J)) * ((C.p + 1) * J) = γ * (2 * m : ℕ) / (q + 1) - 1 := by
      rw [hγb_def, hM]; push_cast; field_simp
    rw [e]
    have hq : (0 : ℚ) < q + 1 := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ hq]
    have hdiv : lo + F < (hr + 1) * (q + 1) := by
      rw [hhr, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ (by omega)
    have hfl : γ * ((2 * m : ℕ) : ℚ) < F + 1 := by rw [hFq]; exact Nat.lt_floor_add_one _
    have : ((lo + F + 1 : ℕ) : ℚ) ≤ ((hr + 1) * (q + 1) : ℕ) := by exact_mod_cast hdiv
    push_cast at this
    nlinarith [show (0 : ℚ) ≤ lo from Nat.cast_nonneg _]
  · rw [hhr]
    refine Nat.div_le_of_le_mul ?_
    have : lo + F ≤ M := by omega
    rw [hM] at this; linarith [Nat.mul_comm (q + 1) ((C.p + 1) * J)]
  · rw [hhr]; exact Nat.mul_div_le _ _

/-- Separators for every `γₑ` and every even size: the fitted LPS block network when
    `γmin ≤ γₑ` and the size is above the threshold, a bitonic sort otherwise. -/
def net (γₑ : ℚ) (m : ℕ) : ComparatorNetwork (2 * m) :=
  if C.γmin ≤ γₑ then C.toFitCfg.family.net m else bitonicNetwork (2 * m)

theorem family_net_of_le {m : ℕ} (hm : C.X₀ * C.colHalf ≤ m) :
    C.toFitCfg.family.net m = FitCfg.fitHalver (C := C.toFitCfg) m hm := by
  unfold FitCfg.family; exact dite_eq_left_of_eq_true (eq_true hm)

theorem family_net_of_lt {m : ℕ} (hm : ¬ C.X₀ * C.colHalf ≤ m) :
    C.toFitCfg.family.net m = bitonicNetwork (2 * m) := by
  unfold FitCfg.family; exact dite_eq_right_of_eq_false (eq_false hm)

theorem net_isSeparator (γₑ : ℚ) (hγ2 : γₑ ≤ 1 / 2) (m : ℕ) :
    IsSeparator (C.net γₑ m) γₑ C.ε := by
  have sorted : IsSeparator (bitonicNetwork (2 * m)) γₑ C.ε := fun v ↦ by
    rw [bitonicNetwork_exec_perm]
    exact ⟨sepInitial_id (by exact_mod_cast C.hε.le),
      sepInitial_id (α := (Fin (2 * m))ᵒᵈ) (by exact_mod_cast C.hε.le)⟩
  unfold net
  by_cases hγ : C.γmin ≤ γₑ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hγ)]
    by_cases hm : C.X₀ * C.colHalf ≤ m
    · rw [C.family_net_of_le hm]; exact C.fitHalver_isSeparator m hm hγ hγ2
    · rw [C.family_net_of_lt hm]; exact sorted
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hγ)]; exact sorted

theorem net_isHalver (γₑ : ℚ) (m : ℕ) : IsEpsilonHalver (C.net γₑ m) C.ε := by
  unfold net
  by_cases hγ : C.γmin ≤ γₑ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hγ)]; exact C.toFitCfg.family.isHalver m
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hγ)]
    exact ComparatorNetwork.Sorts.isEpsilonHalver (bitonicNetwork_sorts _)
      (by exact_mod_cast C.hε.le)

theorem net_depth_le {γₑ : ℚ} (hγ : C.γmin ≤ γₑ) (m : ℕ) : (C.net γₑ m).depth ≤ C.depth := by
  unfold net
  rw [ite_eq_left_of_eq_true _ _ (eq_true hγ)]
  exact C.toFitCfg.family.depth_le m

/-- The LPS block separators as a `SepNets` family: one block network per separator, so
    depth `C.depth` instead of `sepLevels γ + 1` halvers. -/
def nets : SepNets C.γmin C.ε where
  net := C.net
  depth := C.depth
  sizeFactor := C.depth
  isSep γₑ h m := C.net_isSeparator γₑ h m
  isHalver γₑ m := C.net_isHalver γₑ m
  depth_le _ h m := C.net_depth_le h m
  size_le γₑ h m := by
    have h1 := size_le_half_n_mul_depth (C.net γₑ m)
    have h2 := C.net_depth_le h m
    have : 2 * (C.net γₑ m).size ≤ 2 * (m * C.depth) := by
      calc _ ≤ 2 * m * (C.net γₑ m).depth := h1
        _ ≤ 2 * m * C.depth := Nat.mul_le_mul_left _ h2
        _ = _ := by ring
    omega

end SepCfg

/-- The configuration used by the main theorem (`scripts/constants/block.py`): degree `242`,
    `4` merge rounds, run lengths up to `2^19`, `γmin = 1/342`, `ε = 347/100000`. Depth `1130`. -/
def sepCfg : SepCfg where
  p := 241
  T := 4
  a := 19
  l := 8
  Jlo := 516017
  X₀ := 2483
  c := 39
  ε := 347 / 100000
  γmin := 1 / 342
  hp := by norm_num
  hp4 := by norm_num
  hl := by norm_num
  hX₀ := le_rfl
  hpX := by norm_num
  hJlo := by norm_num
  hJ := by norm_num
  hε := by norm_num
  hε2 := by norm_num
  hpar := by norm_num
  hc := by norm_num
  hcD := by norm_num
  hγmin := by norm_num
  hγmin2 := by norm_num
  hsep := by norm_num

theorem sepCfg_depth : sepCfg.depth = 1130 := by decide +kernel

end LPS

end
