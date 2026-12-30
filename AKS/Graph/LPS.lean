module
/-
  # LPS Ramanujan Graphs

  The explicit graph of Lubotzky, Phillips, Sarnak, *Ramanujan graphs* (1988), Theorem 4.4, as a
  computable `RegularGraph (q + 1) (p + 1)`, for primes `p ≠ q` that are `1` mod `4`.

  - Vertices are the points of the projective line over `ZMod q`: `i < q` is `(i : 1)`, and `q` is
    `(1 : 0)`.
  - Port `i` applies the matrix of the `i`th quaternion of norm `p`. The reverse port is that of
    the conjugate quaternion, since the product of the two matrices is the scalar `p`.

  Key result: `LPS.spectralGap_graph_le`, the Ramanujan bound `2 * √p / (p + 1)`.
-/

public import AKS.Deps.LPS
public import AKS.Graph.Eigenvalue
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Matrix

namespace LPS

variable {p q : ℕ}

/-! **Quaternions of norm `p`, as a list** -/

/-- The integers from `-√p` to `√p`. -/
def coords (p : ℕ) : List ℤ := (List.range (2 * p.sqrt + 1)).map fun i : ℕ ↦ (i : ℤ) - p.sqrt

/-- The elements of `shell p`, in lexicographic order. -/
def shellList (p : ℕ) : List (ℤ × ℤ × ℤ × ℤ) :=
  (coords p ×ˢ coords p ×ˢ coords p ×ˢ coords p).filter fun t ↦
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = p ∧ 0 < t.1 ∧ t.1 % 2 = 1

theorem mem_coords {x : ℤ} (h : x ^ 2 ≤ p) : x ∈ coords p := by
  have a : x.natAbs ≤ p.sqrt := by
    rw [Nat.le_sqrt']
    zify
    rwa [sq_abs]
  simp only [coords, List.mem_map, List.mem_range]
  exact ⟨(x + p.sqrt).toNat, by omega, by omega⟩

theorem mem_shellList {t : ℤ × ℤ × ℤ × ℤ} : t ∈ shellList p ↔ t ∈ shell p := by
  obtain ⟨a, b, c, d⟩ := t
  simp only [shellList, shell, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
  refine and_congr_left fun h ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have le : ∀ x : ℤ, x ^ 2 ≤ p → -(p : ℤ) ≤ x ∧ x ≤ p := fun x hx ↦
      ⟨by nlinarith [sq_nonneg (x + 1)], by nlinarith [sq_nonneg (x - 1)]⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨le a (by nlinarith), le b (by nlinarith), le c (by nlinarith), le d (by nlinarith)⟩
  · refine List.pair_mem_product.mpr ⟨?_, List.pair_mem_product.mpr ⟨?_,
      List.pair_mem_product.mpr ⟨?_, ?_⟩⟩⟩
    exacts [mem_coords (by nlinarith), mem_coords (by nlinarith), mem_coords (by nlinarith),
      mem_coords (by nlinarith)]

theorem nodup_shellList : (shellList p).Nodup := by
  have c : (coords p).Nodup :=
    List.nodup_range.map fun i j h ↦ by simpa using h
  exact (c.product (c.product (c.product c))).filter _

theorem toFinset_shellList : (shellList p).toFinset = shell p := by
  ext t; rw [List.mem_toFinset, mem_shellList]

theorem length_shellList (hp : p.Prime) (hp4 : p % 4 = 1) : (shellList p).length = p + 1 := by
  rw [← List.toFinset_card_of_nodup nodup_shellList, toFinset_shellList, card_shell hp hp4]

/-! **Conjugation** -/

/-- The conjugate quaternion. -/
def conj (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (t.1, -t.2.1, -t.2.2.1, -t.2.2.2)

theorem conj_conj (t : ℤ × ℤ × ℤ × ℤ) : conj (conj t) = t := by simp [conj]

theorem conj_mem {t : ℤ × ℤ × ℤ × ℤ} (h : t ∈ shellList p) : conj t ∈ shellList p := by
  rw [mem_shellList] at h ⊢
  simp only [shell, conj, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, even_two,
    Even.neg_pow] at h ⊢
  exact ⟨by omega, h.2⟩

theorem norm_of_mem {t : ℤ × ℤ × ℤ × ℤ} (h : t ∈ shellList p) :
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = p := by
  rw [mem_shellList] at h
  exact (Finset.mem_filter.mp h).2.1

theorem matrix_conj_mul [Fact q.Prime] {t : ℤ × ℤ × ℤ × ℤ} (h : t ∈ shellList p) :
    matrix q (conj t) * matrix q t = (p : ZMod q) • 1 := by
  have n : ((t.1 : ZMod q)) ^ 2 + (t.2.1 : ZMod q) ^ 2 + (t.2.2.1 : ZMod q) ^ 2 +
      (t.2.2.2 : ZMod q) ^ 2 = p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) (norm_of_mem h)
  have r := (Nat.find_spec (exists_isResidue q)).2
  change ((residue q / q : ℕ) : ZMod q) ^ 2 + ((residue q % q : ℕ) : ZMod q) ^ 2 + 1 = 0 at r
  simp only [matrix, conj, Int.cast_neg]
  generalize ((residue q / q : ℕ) : ZMod q) = x at r
  generalize ((residue q % q : ℕ) : ZMod q) = y at r
  generalize (t.1 : ZMod q) = a at n
  generalize (t.2.1 : ZMod q) = b at n
  generalize (t.2.2.1 : ZMod q) = c at n
  generalize (t.2.2.2 : ZMod q) = d at n
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination n - (b ^ 2 + d ^ 2) * r
  · ring
  · ring
  · linear_combination n - (b ^ 2 + d ^ 2) * r

/-! **The projective line** -/

/-- A representative of the `i`th point of the projective line. -/
def point (q : ℕ) (i : Fin (q + 1)) : Fin 2 → ZMod q :=
  if i.val < q then ![(i.val : ZMod q), 1] else ![1, 0]

/-- The point of the projective line that `v` represents. -/
def index (q : ℕ) [NeZero q] (v : Fin 2 → ZMod q) : Fin (q + 1) :=
  if v 1 = 0 then Fin.last q else (⟨(v 0 * (v 1)⁻¹).val, ZMod.val_lt _⟩ : Fin q).castSucc

theorem point_ne_zero [Fact q.Prime] (i : Fin (q + 1)) : point q i ≠ 0 := by
  unfold point
  split_ifs
  · exact fun h ↦ one_ne_zero (congrFun h 1)
  · exact fun h ↦ one_ne_zero (congrFun h 0)

theorem index_point [Fact q.Prime] (i : Fin (q + 1)) : index q (point q i) = i := by
  unfold index point
  by_cases h : i.val < q
  · ext; simp [h, ZMod.val_natCast_of_lt h]
  · ext; simp [h]; omega

theorem index_smul [Fact q.Prime] {c : ZMod q} (hc : c ≠ 0) (v : Fin 2 → ZMod q) :
    index q (c • v) = index q v := by
  unfold index
  by_cases h : v 1 = 0
  · simp [h]
  · have e : c * v 0 * (c * v 1)⁻¹ = v 0 * (v 1)⁻¹ := by field_simp
    simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, h, or_self, ite_false, e]

theorem point_index [Fact q.Prime] {v : Fin 2 → ZMod q} (hv : v ≠ 0) :
    ∃ c : ZMod q, c ≠ 0 ∧ point q (index q v) = c • v := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨(v 0)⁻¹, inv_ne_zero h0, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [index, point, h, h0]
  · refine ⟨(v 1)⁻¹, inv_ne_zero h, funext fun i ↦ ?_⟩
    have l := ZMod.val_lt (v 0 * (v 1)⁻¹)
    fin_cases i <;> simp [index, point, h, l, mul_comm]

/-! **The graph** -/

/-- The quaternion of a port. -/
def port (hp : p.Prime) (hp4 : p % 4 = 1) (i : Fin (p + 1)) : ℤ × ℤ × ℤ × ℤ :=
  (shellList p)[i.val]'(by rw [length_shellList hp hp4]; exact i.isLt)

theorem port_mem (hp : p.Prime) (hp4 : p % 4 = 1) (i : Fin (p + 1)) :
    port hp hp4 i ∈ shellList p := List.getElem_mem _

/-- The port of the conjugate quaternion. -/
def reverse (hp : p.Prime) (hp4 : p % 4 = 1) (i : Fin (p + 1)) : Fin (p + 1) :=
  ⟨(shellList p).idxOf (conj (port hp hp4 i)), by
    have := List.idxOf_lt_length_of_mem (conj_mem (port_mem hp hp4 i))
    rwa [length_shellList hp hp4] at this⟩

theorem port_reverse (hp : p.Prime) (hp4 : p % 4 = 1) (i : Fin (p + 1)) :
    port hp hp4 (reverse hp hp4 i) = conj (port hp hp4 i) := List.getElem_idxOf _

theorem reverse_reverse (hp : p.Prime) (hp4 : p % 4 = 1) (i : Fin (p + 1)) :
    reverse hp hp4 (reverse hp hp4 i) = i := by
  ext
  change (shellList p).idxOf (conj (port hp hp4 (reverse hp hp4 i))) = i.val
  rw [port_reverse, conj_conj]
  exact nodup_shellList.idxOf_getElem _ _

theorem natCast_ne_zero (hp : p.Prime) [hq : Fact q.Prime] (hpq : p ≠ q) : (p : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq.out hp]
  exact hpq.symm

theorem matrix_mulVec_ne_zero (hp : p.Prime) [Fact q.Prime] (hpq : p ≠ q)
    {t : ℤ × ℤ × ℤ × ℤ} (ht : t ∈ shellList p) {v : Fin 2 → ZMod q} (hv : v ≠ 0) :
    matrix q t *ᵥ v ≠ 0 := fun h ↦ by
  have e := congrArg (matrix q (conj t) *ᵥ ·) h
  simp only [mulVec_mulVec, matrix_conj_mul ht, smul_mulVec, one_mulVec, mulVec_zero] at e
  exact (smul_ne_zero (natCast_ne_zero hp hpq) hv) e

/-- Applying a matrix is well defined on the projective line. -/
theorem index_mulVec_point_index [Fact q.Prime] (A : Matrix (Fin 2) (Fin 2) (ZMod q))
    {v : Fin 2 → ZMod q} (hv : v ≠ 0) :
    index q (A *ᵥ point q (index q v)) = index q (A *ᵥ v) := by
  obtain ⟨c, hc, e⟩ := point_index hv
  rw [e, mulVec_smul, index_smul hc]

/-- The graph of LPS Theorem 4.4. -/
def graph (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime] (hpq : p ≠ q) :
    RegularGraph (q + 1) (p + 1) where
  rot x := (index q (matrix q (port hp hp4 x.2) *ᵥ point q x.1), reverse hp hp4 x.2)
  rot_involution x := by
    refine Prod.ext ?_ (reverse_reverse hp hp4 x.2)
    simp only [port_reverse]
    rw [index_mulVec_point_index _
        (matrix_mulVec_ne_zero hp hpq (port_mem hp hp4 _) (point_ne_zero _)),
      mulVec_mulVec, matrix_conj_mul (port_mem hp hp4 _), smul_mulVec, one_mulVec,
      index_smul (natCast_ne_zero hp hpq), index_point]

/-- The Ramanujan bound. -/
theorem spectralGap_graph_le (hp : p.Prime) (hp4 : p % 4 = 1) [Fact q.Prime] (hq4 : q % 4 = 1)
    (hpq : p ≠ q) : spectralGap (graph hp hp4 hpq) ≤ 2 * √p / (p + 1) := by
  have h := spectralGap_le_of_eigenvalue (graph hp hp4 hpq) p.succ_pos (β := 2 * √p)
    (by positivity) fun μ f nc eigen ↦ ?_
  · simpa using h
  refine eigenvalue_le hp hp4 hq4 hpq (f := fun v ↦ f (index q v)) ?_ ?_ fun v hv ↦ ?_
  · intro c v hc
    exact congrArg f (index_smul hc v)
  · obtain ⟨u, v, n⟩ := nc
    exact ⟨point q u, point q v, point_ne_zero u, point_ne_zero v, by simpa only [index_point]⟩
  · rw [← eigen (index q v), ← toFinset_shellList, List.sum_toFinset _ nodup_shellList,
      ← Fin.sum_univ_fun_getElem]
    refine Fintype.sum_equiv (finCongr (length_shellList hp hp4)) _ _ fun i ↦ ?_
    exact congrArg f (index_mulVec_point_index _ hv).symm

end LPS

end
