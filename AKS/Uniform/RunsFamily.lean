module
/-
  # The Run Merger as a Uniform Family

  `mergerFamily`: the run merger `runMerger D R a l` (`AKS/Halver/BlockMerge.lean`) as a uniform
  family, indexed by `MergerParams`, with partner and depth programs of cost at most
  `mergerC (b + 1)^5`; `mergerFamily_equiv`: its networks are `runMerger D R a l` up to swapping
  comparators on disjoint wires.
-/
public import AKS.Uniform.RunsCost4

@[expose] public section

namespace Uniform

/-! **Polynomial bounds on the costs** -/

theorem stateCost_le (S₀ : ℕ) : stateCost S₀ ≤ 21 * 10 ^ 6 * (S₀ + 1) ^ 3 := by
  unfold stateCost smallCost
  have e1 : (S₀ + 1) * (14 * (S₀ + 1) ^ 2 + 1) = 14 * (S₀ + 1) ^ 3 + (S₀ + 1) := by ring
  have a1 : (S₀ + 3) ^ 3 ≤ 27 * (S₀ + 1) ^ 3 := by
    calc (S₀ + 3) ^ 3 ≤ (3 * (S₀ + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 27 * (S₀ + 1) ^ 3 := by ring
  have b1 : S₀ + 1 ≤ (S₀ + 1) ^ 3 := by
    calc S₀ + 1 = (S₀ + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have b2 : (S₀ + 1) ^ 2 ≤ (S₀ + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem bitonicCost_le (S₀ : ℕ) : bitonicCost S₀ ≤ 600 * (S₀ + 1) ^ 3 := by
  unfold bitonicCost
  have e1 : (S₀ + 1) * (14 * (S₀ + 1) ^ 2 + 1) = 14 * (S₀ + 1) ^ 3 + (S₀ + 1) := by ring
  have a1 : (S₀ + 4) ^ 3 ≤ 64 * (S₀ + 1) ^ 3 := by
    calc (S₀ + 4) ^ 3 ≤ (4 * (S₀ + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 64 * (S₀ + 1) ^ 3 := by ring
  have b1 : S₀ + 1 ≤ (S₀ + 1) ^ 3 := by
    calc S₀ + 1 = (S₀ + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have b2 : (S₀ + 1) ^ 2 ≤ (S₀ + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem posCost_le (S₀ : ℕ) : posCost S₀ ≤ 63 * 10 ^ 6 * (S₀ + 1) ^ 3 := by
  unfold posCost smallCost
  have := stateCost_le S₀
  have := bitonicCost_le S₀
  have b1 : 1 ≤ (S₀ + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have b2 : (S₀ + 1) ^ 2 ≤ (S₀ + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem posValCost_le (S₀ : ℕ) : posValCost S₀ ≤ 73 * 10 ^ 6 * (S₀ + 1) ^ 5 := by
  unfold posValCost smallCost
  have h1 := Nat.mul_le_mul_left ((S₀ + 1) ^ 2) (Nat.add_le_add_right (posCost_le S₀) 1)
  have e1 : (S₀ + 1) ^ 2 * (63 * 10 ^ 6 * (S₀ + 1) ^ 3 + 1) =
      63 * 10 ^ 6 * (S₀ + 1) ^ 5 + (S₀ + 1) ^ 2 := by ring
  have a1 : (S₀ + 3) ^ 3 ≤ 27 * (S₀ + 1) ^ 3 := by
    calc (S₀ + 3) ^ 3 ≤ (3 * (S₀ + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 27 * (S₀ + 1) ^ 3 := by ring
  have b1 : 1 ≤ (S₀ + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have b2 : (S₀ + 1) ^ 2 ≤ (S₀ + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have b3 : (S₀ + 1) ^ 3 ≤ (S₀ + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem bsCost_le (S₀ : ℕ) : bsCost S₀ ≤ 34 * 10 ^ 6 * (S₀ + 1) ^ 3 := by
  unfold bsCost smallCost
  have := stateCost_le S₀
  have b1 : 1 ≤ (S₀ + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have b2 : (S₀ + 1) ^ 2 ≤ (S₀ + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem labelCost_le (S₀ : ℕ) : labelCost S₀ ≤ 42 * 10 ^ 6 * (S₀ + 1) ^ 4 := by
  unfold labelCost smallCost
  have h1 := Nat.mul_le_mul (show S₀ ≤ S₀ + 1 by omega) (Nat.add_le_add_right (bsCost_le S₀) 1)
  have e1 : (S₀ + 1) * (34 * 10 ^ 6 * (S₀ + 1) ^ 3 + 1) =
      34 * 10 ^ 6 * (S₀ + 1) ^ 4 + (S₀ + 1) := by ring
  have b0 : S₀ + 1 ≤ (S₀ + 1) ^ 4 := by
    calc S₀ + 1 = (S₀ + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have b2 : (S₀ + 1) ^ 2 ≤ (S₀ + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem mergerCost_le (S₀ : ℕ) : mergerCost S₀ ≤ 2 * 10 ^ 8 * (S₀ + 1) ^ 5 := by
  unfold mergerCost smallCost
  have := posValCost_le S₀
  have := bitonicCost_le S₀
  have := labelCost_le S₀
  have b1 : 1 ≤ (S₀ + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have b2 : (S₀ + 1) ^ 2 ≤ (S₀ + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have b3 : (S₀ + 1) ^ 3 ≤ (S₀ + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have b4 : (S₀ + 1) ^ 4 ≤ (S₀ + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

/-- `(B + 4)^5 ≤ 1024 (B + 1)^5`. -/
theorem pow5_shift (B : ℕ) : (B + 3 + 1) ^ 5 ≤ 1024 * (B + 1) ^ 5 := by
  calc (B + 3 + 1) ^ 5 ≤ (4 * (B + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ = 1024 * (B + 1) ^ 5 := by ring

/-! **The family** -/

/-- Parameters of a run merger: `D ≤ 2^l` runs of length `2^a` on `R ≤ D 2^a` rows. -/
structure MergerParams where
  D : ℕ
  R : ℕ
  a : ℕ
  l : ℕ
  hD : D ≤ 2 ^ l
  hR : R ≤ D * 2 ^ a

/-- The merger family's cost constant. -/
def mergerC : ℕ := 2 * 10 ^ 8 * 1024

/-- Bounds from the inputs' bit length `B`. -/
theorem merger_bounds {p : MergerParams} {xs : List ℕ}
    (h : ∀ x ∈ [p.D, p.R, p.a, p.l, 2 ^ (p.a + p.l)], x ∈ xs) :
    p.a + p.l + 2 ≤ (maxIn xs).size + 3 ∧ p.R + 1 + p.D < 2 ^ ((maxIn xs).size + 3) ∧
      ∀ x ∈ xs, x < 2 ^ ((maxIn xs).size + 3) := by
  set B := (maxIn xs).size
  have hX : maxIn xs < 2 ^ B := Nat.lt_size_self _
  have hB : 2 ^ (B + 3) = 8 * 2 ^ B := by rw [pow_add]; ring
  have hN : 2 ^ (p.a + p.l) < 2 ^ B := lt_of_le_of_lt (le_maxIn (h _ (by simp))) hX
  have hal : p.a + p.l < B := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hN
  have hD : p.D ≤ maxIn xs := le_maxIn (h _ (by simp))
  have hR : p.R ≤ maxIn xs := le_maxIn (h _ (by simp))
  refine ⟨by omega, by omega, fun x hx ↦ ?_⟩
  have := le_maxIn hx
  omega

/-- The run merger as a uniform family. -/
def mergerFamily :
    Family (fun p : MergerParams ↦ p.R) (fun p ↦ mergerLayered p.D p.R p.a p.l)
      (fun p ↦ [p.D, p.R, p.a, p.l, 2 ^ (p.a + p.l)]) where
  partnerProg := mergerPartnerProg
  depthProg := mergerDepthProg
  c := mergerC
  d := 5
  partner_eval p w τ := by
    show mergerPartnerProg.eval [p.D, p.R, p.a, p.l, 2 ^ (p.a + p.l), w.val, τ] = _
    rw [mergerPartnerProg_eval p.hD p.hR w.isLt rfl, mergerPartnerVal_eq p.hD p.hR w τ]
  depth_eval p := mergerDepthProg_eval _ _ _ _ _
  partner_cost p w τ := by
    show mergerPartnerProg.cost [p.D, p.R, p.a, p.l, 2 ^ (p.a + p.l), w.val, τ] ≤ _
    obtain ⟨hal, hRD, hin⟩ := merger_bounds (p := p)
      (xs := p.R :: [p.D, p.R, p.a, p.l, 2 ^ (p.a + p.l)] ++ [w.val, τ]) (by simp)
    set B := (maxIn (p.R :: [p.D, p.R, p.a, p.l, 2 ^ (p.a + p.l)] ++ [w.val, τ])).size
    have k1 := mergerPartnerProg_cost (S₀ := B + 3) (by omega) hal p.hD p.hR w.isLt rfl hRD
      (hin τ (by simp))
    have k2 := mergerCost_le (B + 3)
    have k3 := pow5_shift B
    unfold mergerC
    omega
  depth_cost p := by
    obtain ⟨-, -, hin⟩ := merger_bounds (p := p)
      (xs := p.R :: [p.D, p.R, p.a, p.l, 2 ^ (p.a + p.l)]) (by simp)
    set B := (maxIn (p.R :: [p.D, p.R, p.a, p.l, 2 ^ (p.a + p.l)])).size
    have k1 := mergerDepthProg_cost (S₀ := B + 3) (by omega) fun x hx ↦
      hin x (List.mem_cons_of_mem _ hx)
    have k3 := pow5_shift B
    have b2 : (B + 3 + 1) ^ 2 ≤ (B + 3 + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have b1 : 1 ≤ (B + 3 + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    unfold mergerC
    unfold smallCost at k1
    omega

/-- The family's networks are the run mergers, up to swapping comparators on disjoint wires. -/
theorem mergerFamily_equiv (p : MergerParams) :
    NetEquiv (mergerLayered p.D p.R p.a p.l).net (runMerger p.D p.R p.a p.l) :=
  mergerLayered_equiv _ _ _ _

end Uniform

end
