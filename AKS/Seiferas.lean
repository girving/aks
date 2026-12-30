module
/-
  # Main Theorem: O(log n)-Depth Sorting Networks

  Assembles the Seiferas (2009) separator-based sorting network construction
  into a single `network n : ComparatorNetwork n` for all `n`.

  For `n ≥ 1024` (i.e., `10 ≤ ⌈log₂ n⌉`), uses `seiferasNetwork` at
  power-of-2 size `2^⌈log₂ n⌉`, then `restrictWires` down to `n`.
  For `n < 1024`, uses `bitonicNetwork` (Batcher's bitonic sort).

  Four results:
  1. `network_sorts`: the network sorts all inputs
  2. `network_depth_le`: `depth ≤ 26730 * ⌈log₂ n⌉`  (O(log n))
  3. `network_size_le`: `size ≤ 13365 * n * ⌈log₂ n⌉`  (O(n log n)), by counting comparators
     (`seiferasNetwork_size_le`). For `n` not a power of two this is no better than `n/2 · depth`,
     because the network is built on `2^⌈log₂ n⌉ < 2n` wires.
  4. `network_size_le_pow2`: `2 * size ≤ 13365 * k * n` for `n = 2^k ≥ 1024`, half of `n/2 · depth`
-/

public import AKS.Bags.Size
public import AKS.Sort.ZeroOne

@[expose] public section

/-! **Definition** -/

/-- O(log n)-depth sorting network for any `n`.
    Uses Seiferas's separator-based construction for `n ≥ 1024`,
    Batcher's bitonic sort for smaller inputs. -/
def network (n : ℕ) : ComparatorNetwork n :=
  if h : 1024 ≤ n then
    (seiferasNetwork seiferasParams (Nat.clog 2 n)).restrictWires n
      (Nat.le_pow_clog (by omega) n)
  else
    bitonicNetwork n

/-! **Correctness** -/

theorem network_sorts (n : ℕ) : (network n).Sorts := by
  unfold network; split
  case isTrue h =>
    have hk : 10 ≤ Nat.clog 2 n :=
      (show (10 : ℕ) = Nat.clog 2 1024 by decide +kernel) ▸ Nat.clog_mono_right 2 h
    exact restrictWires_sorts _ _ _ (fun v ↦ (seiferasNetwork_sorts _ _ hk) _ v)
  case isFalse => exact bitonicNetwork_sorts n

/-! **Depth** -/

theorem network_depth_le (n : ℕ) :
    (network n).depth ≤ 26730 * Nat.clog 2 n := by
  set C := 26730
  unfold network; split
  case isTrue h =>
    have hk : 10 ≤ Nat.clog 2 n :=
      (show (10 : ℕ) = Nat.clog 2 1024 by decide +kernel) ▸ Nat.clog_mono_right 2 h
    exact (restrictWires_depth_le _ _ _).trans
      ((seiferasNetwork_depth_le _ _ hk seiferasParams_stageDepth).trans
        (Nat.mul_le_mul_right _ seiferasParams_depth_le))
  case isFalse h =>
    set k := Nat.clog 2 n
    calc (bitonicNetwork n).depth
        ≤ k ^ 2 := bitonicNetwork_depth_le n
      _ = k * k := by ring
      _ ≤ C * k := by
          apply Nat.mul_le_mul_right
          calc k ≤ Nat.clog 2 1023 := Nat.clog_mono_right 2 (by omega)
            _ ≤ C := by decide +kernel

/-! **Size** -/

/-- The Seiferas network on `2^k` wires: `2 · size ≤ 13365 · k · 2^k`. -/
theorem seiferas_size_le (k : ℕ) (hk : 10 ≤ k) :
    2 * (seiferasNetwork seiferasParams k).size ≤ 13365 * k * 2 ^ k := by
  have h := seiferasNetwork_size_le seiferasParams k hk (by rw [seiferasParams_halverDepth]; omega)
  rwa [show seiferasParams.sizeConst = 13365 by decide +kernel] at h

/-- For `n = 2^k ≥ 1024`, nothing is cut off: `2 · size ≤ 13365 · k · n`. -/
theorem network_size_le_pow2 (k : ℕ) (hk : 10 ≤ k) :
    2 * (network (2 ^ k)).size ≤ 13365 * k * 2 ^ k := by
  have h1024 : 1024 ≤ 2 ^ k :=
    (show 1024 = 2 ^ 10 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hk
  unfold network
  rw [dite_eq_left h1024]
  refine le_trans (Nat.mul_le_mul_left 2 (restrictWires_size_le _ _ _)) ?_
  rw [Nat.clog_pow 2 k (by norm_num)]
  exact seiferas_size_le k hk

theorem network_size_le (n : ℕ) :
    (network n).size ≤ 13365 * n * Nat.clog 2 n := by
  unfold network; split
  case isTrue h =>
    set k := Nat.clog 2 n
    have hk : 10 ≤ k :=
      (show (10 : ℕ) = Nat.clog 2 1024 by decide +kernel) ▸ Nat.clog_mono_right 2 h
    -- `2^(k-1) < n`, so `2^k < 2 n`
    have hp : 2 ^ (k - 1) < n := by
      have := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
      rwa [Nat.pred_eq_sub_one] at this
    have h2k : 2 ^ k ≤ 2 * n := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    have hs := (Nat.mul_le_mul_left 2 (restrictWires_size_le _ n
      (Nat.le_pow_clog (by omega) n))).trans (seiferas_size_le k hk)
    have := Nat.mul_le_mul_left (13365 * k) h2k
    nlinarith
  case isFalse h =>
    set k := Nat.clog 2 n
    have hk : k ≤ 10 := (Nat.clog_mono_right 2 (show n ≤ 1023 by omega)).trans (by decide +kernel)
    have h1 := size_le_half_n_mul_depth (bitonicNetwork n)
    have h2 := bitonicNetwork_depth_le n
    have h3 : n * (bitonicNetwork n).depth ≤ n * (k * 10) :=
      Nat.mul_le_mul_left n (h2.trans (by rw [sq]; exact Nat.mul_le_mul_left k hk))
    nlinarith

/-! **Existential version for `comparator` purposes** -/

/-- A pure theorem (no defs) for use with https://github.com/leanprover/comparator -/
theorem networks_exist (n : ℕ) : ∃ net : ComparatorNetwork n, net.Sorts ∧
    net.depth ≤ 26730 * Nat.clog 2 n ∧
    net.size ≤ 13365 * n * Nat.clog 2 n :=
  ⟨network n, network_sorts n, network_depth_le n, network_size_le n⟩

end
