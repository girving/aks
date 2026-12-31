module
/-
  # LPS Edge Labels as Programs

  `colProg (shellList p)` computes `portPerm hp hp4 hpq i`, the column map of one LPS edge
  label, and `colProg ((shellList p).map conj)` its inverse: the inverse follows the reversed
  label, whose quaternion is the conjugate (`port_reverse`). Both cost at most
  `lpsC p · (B + 1)^3` on inputs below `2^B` (`colProg_cost_shell`, `colProg_cost_conj`).
-/

public import AKS.Uniform.LPSCost
public import AKS.Halver.LPS

@[expose] public section

namespace Uniform

open LPS

variable {p q : ℕ}

theorem colProg_neighbor (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime] (hpq : p ≠ q)
    (h5 : q % 8 = 5) (v : Fin (q + 1)) (i : Fin (p + 1)) :
    (colProg (shellList p)).eval [q, v, i] = ((graph hp hp4 hpq).neighbor v i).val := by
  rw [colProg_eval _ h5 v.isLt (by rw [length_shellList hp hp4]; exact i.isLt)]
  rfl

theorem colProg_portPerm (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime] (hpq : p ≠ q)
    (h5 : q % 8 = 5) (v : Fin (q + 1)) (i : Fin (p + 1)) :
    (colProg (shellList p)).eval [q, v, i] = (portPerm hp hp4 hpq i v).val :=
  colProg_neighbor hp hp4 hpq h5 v i

theorem colProg_portPerm_symm (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime] (hpq : p ≠ q)
    (h5 : q % 8 = 5) (v : Fin (q + 1)) (i : Fin (p + 1)) :
    (colProg ((shellList p).map conj)).eval [q, v, i] = ((portPerm hp hp4 hpq i).symm v).val := by
  have hi : i.val < ((shellList p).map conj).length := by
    rw [List.length_map, length_shellList hp hp4]; exact i.isLt
  rw [colProg_eval _ h5 v.isLt hi]
  change _ = ((graph hp hp4 hpq).neighbor v (reverse hp hp4 i)).val
  unfold RegularGraph.neighbor
  simp only [graph, List.getElem_map, port_reverse]
  rfl

/-! **Cost as a polynomial** -/

theorem colCost_le (S₀ n : ℕ) : colCost S₀ n ≤ (6 * 10 ^ 7 + 1500 * n) * (S₀ + 1) ^ 3 := by
  unfold colCost sqrtCost powCost entryCost smallCost
  have h1 : 1 ≤ S₀ + 1 := by omega
  have a1 : S₀ * (S₀ + 1) ^ 2 ≤ (S₀ + 1) ^ 3 := by
    rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (by omega)
  have a2 : (S₀ + 1) ^ 2 ≤ (S₀ + 1) ^ 3 := Nat.pow_le_pow_right h1 (by norm_num)
  have a3 : 1 ≤ (S₀ + 1) ^ 2 := Nat.one_le_pow _ _ h1
  generalize (S₀ + 1) ^ 2 = Y at a1 a2 a3 ⊢
  generalize (S₀ + 1) ^ 3 = Z at a1 a2 ⊢
  have a4 : S₀ ≤ Z := le_trans (Nat.le_mul_of_pos_right _ (by omega)) a1
  have a5 : n * Y ≤ n * Z := Nat.mul_le_mul_left _ a2
  have a6 : n ≤ n * Z := Nat.le_mul_of_pos_right _ (by omega)
  linarith

/-- The constant of the column map's cost for degree `p`. -/
def lpsC (p : ℕ) : ℕ := (6 * 10 ^ 7 + 1500 * (p + 1)) * (p + 4) ^ 3

theorem natAbs_le_of_sq_le {x : ℤ} (h : x ^ 2 ≤ p) : x.natAbs ≤ p := by
  have h1 : ((x.natAbs ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [sq_abs]; exact h
  have h2 : x.natAbs ≤ x.natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : x.natAbs ^ 2 ≤ p := by exact_mod_cast h1
  omega

/-- A port list of `p + 1` quaternions with coordinates at most `p` costs `lpsC p (B + 1)^3`. -/
theorem colProg_cost_le {L : List (ℤ × ℤ × ℤ × ℤ)} (hlen : L.length = p + 1)
    (hc : ∀ t ∈ L, (qa t).natAbs ≤ p ∧ (qb t).natAbs ≤ p ∧ (qc t).natAbs ≤ p ∧ (qd t).natAbs ≤ p)
    {q v i B : ℕ} (hq : 0 < q) (hqB : q < 2 ^ B) (hvB : v < 2 ^ B) (hi : i < p + 1) :
    (colProg L).cost [q, v, i] ≤ lpsC p * (B + 1) ^ 3 := by
  have hp : p < 2 ^ p := Nat.lt_two_pow_self
  have eB : 2 ^ B ≤ 2 ^ (B + p + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ep : 2 ^ p ≤ 2 ^ (B + p + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpS : p < 2 ^ (B + p + 3) := lt_of_lt_of_le hp ep
  have hcS : ∀ x : ℤ, x.natAbs ≤ p → x.natAbs < 2 ^ (B + p + 3) :=
    fun x hx ↦ lt_of_le_of_lt hx hpS
  have c := colProg_cost (S₀ := B + p + 3) (L := L) (v := v) (by omega) hq
    (lt_of_lt_of_le hqB eB) (lt_of_lt_of_le hvB eB) (by rw [hlen]; exact hi)
    (by rw [hlen]; exact hpS) (fun t ht ↦ ⟨hcS _ (hc t ht).1, hcS _ (hc t ht).2.1,
      hcS _ (hc t ht).2.2.1, hcS _ (hc t ht).2.2.2⟩)
  rw [hlen] at c
  refine le_trans c (le_trans (colCost_le _ _) ?_)
  have hx : B + p + 3 + 1 ≤ (p + 4) * (B + 1) := by
    have : B ≤ (p + 4) * B := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_succ]; omega
  have hx3 := Nat.pow_le_pow_left hx 3
  rw [mul_pow] at hx3
  unfold lpsC
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hx3

theorem coords_le {t : ℤ × ℤ × ℤ × ℤ} (ht : t ∈ shellList p) :
    (qa t).natAbs ≤ p ∧ (qb t).natAbs ≤ p ∧ (qc t).natAbs ≤ p ∧ (qd t).natAbs ≤ p := by
  simp only [qa, qb, qc, qd]
  have h := norm_of_mem ht
  have : 0 ≤ t.1 ^ 2 := sq_nonneg _; have : 0 ≤ t.2.1 ^ 2 := sq_nonneg _
  have : 0 ≤ t.2.2.1 ^ 2 := sq_nonneg _; have : 0 ≤ t.2.2.2 ^ 2 := sq_nonneg _
  exact ⟨natAbs_le_of_sq_le (by linarith), natAbs_le_of_sq_le (by linarith),
    natAbs_le_of_sq_le (by linarith), natAbs_le_of_sq_le (by linarith)⟩

theorem colProg_cost_shell (hp : p.Prime) (hp4 : p % 4 = 1) {q v i B : ℕ} (hq : 0 < q)
    (hqB : q < 2 ^ B) (hvB : v < 2 ^ B) (hi : i < p + 1) :
    (colProg (shellList p)).cost [q, v, i] ≤ lpsC p * (B + 1) ^ 3 :=
  colProg_cost_le (length_shellList hp hp4) (fun _ ↦ coords_le) hq hqB hvB hi

theorem colProg_cost_conj (hp : p.Prime) (hp4 : p % 4 = 1) {q v i B : ℕ} (hq : 0 < q)
    (hqB : q < 2 ^ B) (hvB : v < 2 ^ B) (hi : i < p + 1) :
    (colProg ((shellList p).map conj)).cost [q, v, i] ≤ lpsC p * (B + 1) ^ 3 := by
  refine colProg_cost_le (by rw [List.length_map, length_shellList hp hp4]) ?_ hq hqB hvB hi
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  have := coords_le hs
  simpa [qa, qb, qc, qd, conj, Int.natAbs_neg] using this

end Uniform

end
