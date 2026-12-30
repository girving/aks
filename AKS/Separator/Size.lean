module
/-
  # Separator Size

  `separatorNet_size_le`: the prefix-doubling separator on `2 m` wires has at most `5 m d`
  comparators, where `d` is the depth of its halvers. One halver covers all wires, and the prefix
  and suffix halvers at the levels that fit have sizes `2^k m₀` forming a geometric series below
  `2 m` on each side. Counting depth instead charges `2 · (levels + 1) + 1` full halvers.
-/

public import AKS.Separator.General

@[expose] public section

/-- The depth of the halvers inside `separatorNet γ ε`. -/
def sepHalverDepth (γ ε : ℚ) (hε : 0 < ε) : ℕ :=
  (LPS.halversAt (ε / ↑(sepTotalLayers γ))
    (div_pos hε (Nat.cast_pos.mpr (sepTotalLayers_pos γ)))).depth

theorem sepHalverDepth_antitone {γ₁ γ₂ : ℚ} (hγ₁ : 0 < γ₁) (h : γ₁ ≤ γ₂) {ε : ℚ} (hε : 0 < ε) :
    sepHalverDepth γ₂ ε hε ≤ sepHalverDepth γ₁ ε hε := by
  unfold sepHalverDepth
  have ht : sepTotalLayers γ₂ ≤ sepTotalLayers γ₁ := by
    unfold sepTotalLayers; have := numSepLevels_antitone hγ₁ h; omega
  exact LPS.halversAt_depth_antitone _ _ (div_le_div_of_nonneg_left hε.le
    (Nat.cast_pos.mpr (sepTotalLayers_pos γ₂)) (by exact_mod_cast ht))

theorem sepLevelComparators_length_le {n d : ℕ} (f : (m : ℕ) → ComparatorNetwork (2 * m))
    (hf : ∀ m, (f m).size ≤ m * d) (m₀ k : ℕ) :
    (sepLevelComparators n f m₀ k).length ≤
      if 2 * (2 ^ k * m₀) ≤ n then 2 * (2 ^ k * m₀ * d) else 0 := by
  simp only [sepLevelComparators, List.length_append]
  by_cases h : 2 * (2 ^ k * m₀) ≤ n
  · rw [ite_eq_left h, dite_eq_left (show 0 + 2 * (2 ^ k * m₀) ≤ n by omega),
      dite_eq_left (show n - 2 * (2 ^ k * m₀) + 2 * (2 ^ k * m₀) ≤ n by omega)]
    have e := fun o (ho : o + 2 * (2 ^ k * m₀) ≤ n) ↦
      (f (2 ^ k * m₀)).shiftEmbed_size n o ho
    simp only [ComparatorNetwork.size] at e hf
    rw [e, e]
    have := hf (2 ^ k * m₀)
    omega
  · rw [ite_eq_right h, dite_eq_right (show ¬(0 + 2 * (2 ^ k * m₀) ≤ n) by omega),
      dite_eq_right (show ¬(n - 2 * (2 ^ k * m₀) + 2 * (2 ^ k * m₀) ≤ n) by omega)]
    rfl

/-- The prefix and suffix levels below `K` have at most `2 d S` comparators, for a geometric sum
    `S ≤ 2 m` of the half-lengths that fit. -/
theorem sepLevels_length_le {m d : ℕ} (f : (m : ℕ) → ComparatorNetwork (2 * m))
    (hf : ∀ m, (f m).size ≤ m * d) (m₀ : ℕ) (K : ℕ) :
    ∃ S, ((List.range K).reverse.flatMap fun k ↦ sepLevelComparators (2 * m) f m₀ k).length ≤
      2 * d * S ∧ S + m₀ ≤ 2 ^ K * m₀ ∧ S ≤ 2 * m := by
  induction K with
  | zero => exact ⟨0, by simp, by simp, by omega⟩
  | succ K ih =>
    obtain ⟨S, h1, h2, h3⟩ := ih
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, List.length_append]
    have hl := sepLevelComparators_length_le (n := 2 * m) f hf m₀ K
    have e : 2 ^ (K + 1) * m₀ = 2 * (2 ^ K * m₀) := by ring
    by_cases hv : 2 * (2 ^ K * m₀) ≤ 2 * m
    · rw [ite_eq_left hv] at hl
      refine ⟨S + 2 ^ K * m₀, ?_, by omega, by omega⟩
      calc _ ≤ 2 * (2 ^ K * m₀ * d) + 2 * d * S := Nat.add_le_add hl h1
        _ = 2 * d * (S + 2 ^ K * m₀) := by ring
    · rw [ite_eq_right hv] at hl
      exact ⟨S, by omega, by omega, h3⟩

theorem separatorNet_size_le (γ ε : ℚ) (hγ : 0 < γ) (hε : 0 < ε) (m : ℕ) :
    (separatorNet γ ε hγ hε m).size ≤ 5 * m * sepHalverDepth γ ε hε := by
  set fam := LPS.halversAt (ε / ↑(sepTotalLayers γ))
    (div_pos hε (Nat.cast_pos.mpr (sepTotalLayers_pos γ)))
  have hd : sepHalverDepth γ ε hε = fam.depth := rfl
  obtain ⟨S, h1, -, h3⟩ := sepLevels_length_le fam.net fam.size_le
    (sepBaseChunk γ (2 * m)) (numSepLevels γ + 1)
  have h0 := fam.size_le m
  unfold separatorNet
  simp only [ComparatorNetwork.size, List.length_append] at h0 h1 ⊢
  rw [hd]
  calc _ ≤ m * fam.depth + 2 * fam.depth * S := Nat.add_le_add h0 h1
    _ ≤ m * fam.depth + 2 * fam.depth * (2 * m) := by gcongr
    _ = 5 * m * fam.depth := by ring

end
