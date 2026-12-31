module
/-
  # Main Theorem: O(log n)-Depth Sorting Networks

  Assembles the Seiferas (2009) separator-based sorting network construction
  into a single `network n : ComparatorNetwork n` for all `n`.

  For `n ≥ 1024` (i.e., `10 ≤ ⌈log₂ n⌉`), uses `seiferasNetwork` at
  power-of-2 size `2^⌈log₂ n⌉`, then `restrictWires` down to `n`.
  For `n < 1024`, uses `bitonicNetwork` (Batcher's bitonic sort).

  Three results:
  1. `network_sorts`: the network sorts all inputs
  2. `network_depth_le`: `depth ≤ 3055 * ⌈log₂ n⌉`  (O(log n))
  3. `network_size_le`: `size ≤ 1528 * n * ⌈log₂ n⌉`  (O(n log n)), from `size ≤ n/2 · depth`
-/

public import AKS.Bags.Depth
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
    (network n).depth ≤ 3055 * Nat.clog 2 n := by
  set C := 3055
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

/-- `size ≤ n/2 · depth` with the depth bound. -/
theorem network_size_le (n : ℕ) :
    (network n).size ≤ 1528 * n * Nat.clog 2 n := by
  have h1 := size_le_half_n_mul_depth (network n)
  have h2 := Nat.mul_le_mul_left n (network_depth_le n)
  have : n * (3055 * Nat.clog 2 n) ≤ 2 * (1528 * n * Nat.clog 2 n) := by
    have : n * (3055 * Nat.clog 2 n) + n * Nat.clog 2 n = 2 * (1528 * n * Nat.clog 2 n) := by ring
    omega
  omega

/-! **Existential version for `comparator` purposes** -/

/-- A pure theorem (no defs) for use with https://github.com/leanprover/comparator -/
theorem networks_exist (n : ℕ) : ∃ net : ComparatorNetwork n, net.Sorts ∧
    net.depth ≤ 3055 * Nat.clog 2 n ∧
    net.size ≤ 1528 * n * Nat.clog 2 n :=
  ⟨network n, network_sorts n, network_depth_le n, network_size_le n⟩

end
