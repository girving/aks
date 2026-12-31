module
/-
  # Block Separators at Every Size

  `LPS.SepCfg.nets`: separators for every effective fraction `γₑ ≥ γmin` and every even size, from
  one configuration of per-round LPS degrees: the fitted network `LPS.SepCfg.fitNet`, and below
  `γmin` or at small sizes a bitonic sort. `LPS.sepCfg` is the configuration of the main theorem.

  Key results:
  - `LPS.SepCfg.nets : SepNets γmin ε`
  - `LPS.sepCfg_depth : LPS.sepCfg.depth = 903`
-/

public import AKS.Separator.BlockFit
public import AKS.Separator.Nets

@[expose] public section

open Finset

namespace LPS

namespace SepCfg

variable {C : SepCfg}

theorem bitonic_depth_small {m : ℕ} (hm : m < C.X₀ * C.H) :
    (bitonicNetwork (2 * m)).depth ≤ C.depth := by
  have hk : Nat.clog 2 (2 * m) ≤ C.cb := Nat.clog_le_of_le_pow (by have := C.hcb; omega)
  exact (bitonicNetwork_depth_le_triangle _).trans ((Nat.div_le_div_right
    (Nat.mul_le_mul hk (Nat.succ_le_succ hk))).trans C.hcD)

variable (C : SepCfg)

/-- Separators for every `γₑ` and every even size: the fitted LPS block network when
    `γmin ≤ γₑ` and the size is above the threshold, a bitonic sort otherwise. -/
def net (γₑ : ℚ) (m : ℕ) : ComparatorNetwork (2 * m) :=
  if C.γmin ≤ γₑ then
    (if hm : C.X₀ * C.H ≤ m then fitNet m hm else bitonicNetwork (2 * m))
  else bitonicNetwork (2 * m)

theorem sorted_isSeparator (γ : ℝ) (m : ℕ) : IsSeparator (bitonicNetwork (2 * m)) γ C.ε :=
  fun v ↦ by
    rw [bitonicNetwork_exec_perm]
    exact ⟨sepInitial_id (by exact_mod_cast C.hε.le),
      sepInitial_id (α := (Fin (2 * m))ᵒᵈ) (by exact_mod_cast C.hε.le)⟩

/-- The network is a `(γ, ε)`-separator for every `γ` with `γₑ ≤ γ ≤ 1/2` or `γmin ≤ γ ≤ 1/2`
    (the fitted network does not depend on `γₑ`). -/
theorem net_isSeparator' (γₑ : ℚ) {γ : ℚ} (hγ2 : γ ≤ 1 / 2) (hγ : γₑ ≤ γ ∨ C.γmin ≤ γ)
    (m : ℕ) : IsSeparator (C.net γₑ m) γ C.ε := by
  unfold net
  by_cases hγₑ : C.γmin ≤ γₑ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hγₑ)]
    by_cases hm : C.X₀ * C.H ≤ m
    · rw [dite_eq_left hm]
      exact fitNet_isSeparator m hm (hγ.elim (hγₑ.trans ·) id) hγ2
    · rw [dite_eq_right hm]; exact C.sorted_isSeparator _ m
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hγₑ)]; exact C.sorted_isSeparator _ m

theorem net_depth_le {γₑ : ℚ} (hγ : C.γmin ≤ γₑ) (m : ℕ) : (C.net γₑ m).depth ≤ C.depth := by
  unfold net
  rw [ite_eq_left_of_eq_true _ _ (eq_true hγ)]
  by_cases hm : C.X₀ * C.H ≤ m
  · rw [dite_eq_left hm]; exact fitNet_depth_le m hm
  · rw [dite_eq_right hm]; exact bitonic_depth_small (by omega)

/-- The LPS block separators as a `SepNets` family: one block network per separator. -/
def nets : SepNets C.γmin C.ε where
  net := C.net
  depth := C.depth
  sizeFactor := C.depth
  isSep γₑ h m := C.net_isSeparator' γₑ h (.inl le_rfl) m
  isHalf γₑ m := by
    have := C.net_isSeparator' γₑ (γ := 1 / 2) le_rfl (.inr C.hγmin2) m
    push_cast at this; exact this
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

/-! **The configuration of the main theorem** -/

/-- Round primes: degrees `4094, 510, 62, 62`. -/
def sepP : ℕ → ℕ
  | 0 => 4093
  | 1 => 509
  | _ => 61

/-- Runs are merged `2^l t` at a time. -/
def sepL : ℕ → ℕ
  | 0 => 12
  | 1 => 9
  | _ => 6

/-- Runs have length up to `2^a t`. -/
def sepA : ℕ → ℕ
  | 0 => 11
  | 1 => 14
  | _ => 17

/-- Upper bounds on the gaps `2√p / (p + 1)`. -/
def sepBu : ℕ → ℚ
  | 0 => 31254 / 1000000
  | 1 => 884748 / 10000000
  | _ => 2519437 / 10000000

def sepPrimes : Primes where
  p := sepP
  hp t := by rcases t with _ | _ | t <;> simp only [sepP] <;> norm_num
  hp4 t := by rcases t with _ | _ | t <;> simp only [sepP]

/-- The configuration used by the main theorem (`rust/search-damped.rs`): `4` rounds of degrees
    `4094, 510, 62, 62` on up to `2^23` rows, `γmin = 1/202`, `ε = 21694/10⁷`. Depth `903`. -/
def sepCfg : SepCfg where
  P := sepPrimes
  T := 4
  a := sepA
  l := sepL
  c := 23
  cb := 35
  H := 4063232
  Rlo := 7999517
  X₀ := 4094
  ε := 21694 / 10000000
  γmin := 1 / 202
  κ := 3618 / 10000
  p₀ := 1 / 404
  βu := sepBu
  hl t := by rcases t with _ | _ | t <;> simp only [sepP, sepL, sepPrimes] <;> norm_num
  ha t := by rcases t with _ | _ | t <;> simp only [sepP, sepA, sepPrimes] <;> norm_num
  hR := by norm_num
  hcb := by norm_num
  hcD := by simp only [Finset.sum_range_succ, Finset.sum_range_zero, sepA, sepL]; norm_num
  hX₀ := by norm_num
  hpX t := by rcases t with _ | _ | t <;> simp only [sepP, sepPrimes] <;> norm_num
  hRlo0 := by norm_num
  hRlo := by norm_num
  hε := by norm_num
  hγmin2 := by norm_num
  hT := by norm_num
  hβu t := by rcases t with _ | _ | t <;> simp only [sepBu] <;> norm_num
  hβu2 t := by rcases t with _ | _ | t <;> simp only [sepP, sepBu, sepPrimes] <;> norm_num
  cond := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [Primes.B, Primes.Q, Primes.Δ, Primes.dl, sepPrimes, Finset.sum_range_succ,
        Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
        Finset.prod_Ico_eq_prod_range, sepP, sepBu]) <;> norm_num

theorem sepCfg_depth : sepCfg.depth = 903 := by
  simp only [SepCfg.depth, sepCfg, Finset.sum_range_succ, Finset.sum_range_zero, sepA, sepL]
  norm_num

end LPS

end
