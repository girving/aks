module
/-
  # The Sorting Network on Any Number of Wires as a Uniform Family

  `allFamily P`: `network n` (`AKS/Seiferas.lean`) as a uniform family with parameters `[n]`,
  given a next-prime program `P`. For `n ≥ 1024`, Seiferas's network on `2^k` wires
  (`coreFamily P`, `k = ⌈log₂ n⌉` computed as `(n − 1).size` by `clogProg`) cut down to `n`
  wires (`Family.restrict`); below, bitonic sort (`bitonicUniform`); chosen by `bigSel`
  (`Family.ite`). `allLayered_equiv`: the network is `network n` up to swapping comparators on
  disjoint wires.
-/

public import AKS.Uniform.SeiferasCore
public import AKS.Seiferas

@[expose] public section

namespace Uniform

namespace Core

/-- The wire counts `n ≥ 1024`, where Seiferas's network is used. -/
abbrev BigIdx := {n : ℕ // 1024 ≤ n}

theorem ten_le_clog {n : ℕ} (h : 1024 ≤ n) : 10 ≤ Nat.clog 2 n :=
  (show (10 : ℕ) = Nat.clog 2 1024 by decide +kernel) ▸ Nat.clog_mono_right 2 h

/-- The exponent `⌈log₂ n⌉` of `n ≥ 1024`. -/
def toPow (n : BigIdx) : PowIdx := ⟨Nat.clog 2 n.1, ten_le_clog n.2⟩

/-! **Programs on `[n]`** -/

/-- `⌈log₂ n⌉ = (n − 1).size`. -/
def clogProg : Prog := .set 0 (.size (.sub (.reg 0) (.lit 1)))

theorem clogProg_eval (n : ℕ) : clogProg.eval [n] = Nat.clog 2 n := by
  rw [clog_two_eq_size, clogProg, set_eval]; rfl

/-- `1024` from literals at most `2`. -/
def e1024 : Expr :=
  .mul (.mul (.mul (.mul (.lit 2) (.lit 2)) (.mul (.lit 2) (.lit 2)))
    (.mul (.mul (.lit 2) (.lit 2)) (.mul (.lit 2) (.lit 2)))) (.mul (.lit 2) (.lit 2))

/-- `1` if `1024 ≤ n`, else `0`: `0 < n / 1024`. -/
def bigSel : Prog := .set 0 (.lt (.lit 0) (.div (.reg 0) e1024))

theorem bigSel_eval (n : ℕ) : bigSel.eval [n] = if 1024 ≤ n then 1 else 0 := by
  rw [bigSel, set_eval]
  simp only [Expr.val, e1024, Store.ofList, List.getD_cons_zero]
  split_ifs <;> omega

theorem bigSel_cost (n : ℕ) : bigSel.cost [n] ≤ 10 ^ 7 * ((maxIn (n :: [n])).size + 1) ^ 2 :=
  set0_cost_le _ (by decide) (by decide) _ _ (by simp)

/-! **The pieces** -/

variable (P : NextPrimeProg)

theorem clog_size_le (n : ℕ) : (Nat.clog 2 n).size ≤ (maxIn (2 ^ Nat.clog 2 n :: [n])).size + 1 :=
  ((Nat.size_le_size (Nat.lt_two_pow_self (n := Nat.clog 2 n)).le).trans
    (size_le_maxIn (by simp))).trans (Nat.le_succ _)

/-- Seiferas's network on `2^⌈log₂ n⌉` wires, with parameters `[n]`. -/
def bigCore : Family (fun n : BigIdx ↦ 2 ^ Nat.clog 2 n.1) (fun n ↦ coreLayered P (toPow n))
    (fun n ↦ [n.1]) :=
  ((coreFamily P).comap toPow).recode 1 (fun n ↦ [n.1]) (fun _ ↦ rfl) [clogProg]
    (fun n ↦ by simp [clogProg_eval, toPow]) (10 ^ 7) 2
    (fun p hp n ↦ by
      rw [List.mem_singleton.mp hp]
      exact set0_cost_le _ (by decide) (by decide) _ _ (by simp))
    (fun n x hx ↦ by
      rw [List.mem_singleton.mp hx]
      exact clog_size_le n.1)

/-- Seiferas's network cut down to `n ≥ 1024` wires. -/
def bigLayered (n : BigIdx) : Layered n.1 :=
  (coreLayered P (toPow n)).restrict n.1 (bitonic_le_wires n.1)

/-- Seiferas's network cut down to `n ≥ 1024` wires, with parameters `[n]`. -/
def bigFamily : Family (fun n : BigIdx ↦ n.1) (bigLayered P) (fun n ↦ [n.1]) :=
  (bigCore P).restrict (fun n ↦ n.1) (fun n ↦ bitonic_le_wires n.1)
    (fun n ↦ bitonic_size_wires n.1) 1 (fun _ ↦ rfl) .skip (fun _ ↦ rfl) 1 0
    (fun n ↦ by simp [Prog.cost, Prog.run])

/-- Bitonic sort on `n < 1024` wires. -/
def smallLayered (n : {n : ℕ // ¬1024 ≤ n}) : Layered n.1 :=
  (bitonicLayered (Nat.clog 2 n.1)).restrict n.1 (bitonic_le_wires n.1)

/-! **The network on any number of wires** -/

/-- The sorting network on `n` wires: Seiferas's from `1024` on, bitonic sort below. -/
def allLayered (n : ℕ) : Layered n :=
  iteNet (wires := fun n ↦ n) (1024 ≤ ·) (bigLayered P) smallLayered n

/-- The sorting network on any number `n` of wires, as a uniform family with parameters `[n]`. -/
def allFamily : Family (fun n ↦ n) (allLayered P) (fun n ↦ [n]) :=
  Family.ite (1024 ≤ ·) (bigFamily P) (bitonicUniform.comap Subtype.val) 1 (fun _ ↦ rfl)
    bigSel bigSel_eval (10 ^ 7) 2 bigSel_cost

theorem bigLayered_equiv (n : BigIdx) :
    NetEquiv (bigLayered P n).net ((seiferasNetwork seiferasParams (Nat.clog 2 n.1)).restrictWires
      n.1 (Nat.le_pow_clog (by omega) n.1)) :=
  (Layered.net_restrict _ _ _).symm ▸ NetEquiv.restrictWires (coreLayered_equiv P (toPow n)) n.1 _

/-- The family's network is `network n`, up to swapping comparators on disjoint wires. -/
theorem allLayered_equiv (n : ℕ) : NetEquiv (allLayered P n).net (network n) := by
  by_cases h : 1024 ≤ n
  · have e1 : allLayered P n = bigLayered P ⟨n, h⟩ := by
      unfold allLayered iteNet; exact dite_eq_left h
    have e2 : network n = (seiferasNetwork seiferasParams (Nat.clog 2 n)).restrictWires n
        (Nat.le_pow_clog (by omega) n) := by
      unfold network; exact dite_eq_left h
    rw [e1, e2]
    exact bigLayered_equiv P ⟨n, h⟩
  · have e1 : allLayered P n = smallLayered ⟨n, h⟩ := by
      unfold allLayered iteNet; exact dite_eq_right h
    have e2 : network n = bitonicNetwork n := by
      unfold network; exact dite_eq_right h
    rw [e1, e2]
    exact bitonicUniform_equiv n

end Core

end Uniform

end
