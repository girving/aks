module
/-
  # Iterated Uniform Families

  `Family.iter`: if the stages `L i s`, for `s < T i`, form a uniform family with parameters
  `enc i ++ [s]`, and a program computes the count `T i` with `T i ≤ C (b + 1)^eT`, then running
  stages `0, …, T i − 1` (`Layered.iter`) is a uniform family with parameters `enc i`, with
  constants `iterC`, `iterD`. The partner program walks the `T i` stages, one call of the
  stage-depth program each; the depth program sums the stage depths.
-/

public import AKS.Uniform.IterBound
public import AKS.Uniform.Extend

@[expose] public section

namespace Uniform

variable {ι : Type*} {wires : ι → ℕ} {enc : ι → List ℕ} {L : (i : ι) → ℕ → Layered (wires i)}
  {T : ι → ℕ}

/-- A family of stages at every `s`, cut down to the stages `s < T i`. -/
def Family.stages (F : Family (fun p : ι × ℕ ↦ wires p.1) (fun p ↦ L p.1 p.2) (fun p ↦ enc p.1 ++ [p.2]))
    (T : ι → ℕ) : StageFamily wires L enc T :=
  F.comap Subtype.val

namespace Family

variable (F : StageFamily wires L enc T) {C eT : ℕ}
  (hT : ∀ i, T i ≤ C * ((maxIn (wires i :: enc i)).size + 1) ^ eT)
include hT

/-- The iterated family's partner program costs at most `iterC F cT C k (b + 1)^(iterD F dT eT)`. -/
theorem iter_partner_cost (TP : Prog) {cT dT k : ℕ}
    (hTP : ∀ i, TP.eval (enc i) = T i)
    (hTc : ∀ i, TP.cost (enc i) ≤ cT * ((maxIn (wires i :: enc i)).size + 1) ^ dT)
    (hk : ∀ i, (enc i).length = k) (i : ι) (w : Fin (wires i)) (τ : ℕ) :
    (iterPartner k TP F.depthProg F.partnerProg).cost (enc i ++ [w.val, τ]) ≤
      iterC F cT C k * ((maxIn (wires i :: enc i ++ [w.val, τ])).size + 1) ^ iterD F dT eT := by
  set B := (maxIn (wires i :: enc i ++ [w.val, τ])).size
  set G := iterG F C
  set h := iterH F eT
  set D := iterD F dT eT
  have hB : (maxIn (wires i :: enc i)).size ≤ B :=
    size_maxIn_mono fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact mem_inputs_of_mem_enc hx
  have hτ : τ.size ≤ B := size_le_maxIn (by simp)
  have hw : w.val.size ≤ B := size_le_maxIn (by simp)
  have hX : 1 ≤ B + 1 := by omega
  have h1 : 1 ≤ h := Nat.mul_le_mul (le_max_right eT 1) (le_max_right F.d 1)
  have heh : eT ≤ h := (le_max_left eT 1).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hY1 : 1 ≤ (B + 1) ^ h := Nat.one_le_pow _ _ (by omega)
  have hYB : B + 1 ≤ (B + 1) ^ h := Nat.le_self_pow (by omega) _
  have hEY : (B + 1) ^ eT ≤ (B + 1) ^ h := pow_le_pow_of_le hX heh
  have hYZ : (B + 1) ^ h ≤ (B + 1) ^ D :=
    pow_le_pow_of_le hX ((Nat.le_add_left _ _).trans (le_max_right _ _))
  have hTZ : (B + 1) ^ dT ≤ (B + 1) ^ D := pow_le_pow_of_le hX (le_max_left _ _)
  have hEYZ : (B + 1) ^ eT * (B + 1) ^ h ≤ (B + 1) ^ D := by
    rw [← pow_add]; exact pow_le_pow_of_le hX (le_max_right _ _)
  have hc := iterPartner_cost_le k TP F.depthProg F.partnerProg (enc i) (hk i) w.val τ
    ((3 * G + 2 * C + 2) * (B + 1) ^ h) (G * (B + 1) ^ h)
    (fun s hs ↦ by
      rw [hTP] at hs
      have c := F.stage_depth_le hT i hB s hs
      have c1 : F.depthProg.cost (enc i ++ [s]) ≤ G * (B + 1) ^ h := c.1
      have c2 : (F.depthProg.eval (enc i ++ [s])).size ≤ (C + 1 + G) * (B + 1) ^ h := c.2
      have e : (3 * G + 2 * C + 2) * (B + 1) ^ h =
          G * (B + 1) ^ h + 2 * ((C + 1 + G) * (B + 1) ^ h) := by ring
      omega)
    (fun s hs r hr ↦ by
      rw [hTP] at hs
      rw [show enc i ++ [s, w.val, r] = enc i ++ [s] ++ [w.val, r] by simp]
      exact F.stage_partner_le hT i hB s hs w hw r ((Nat.size_le_size hr).trans hτ))
  rw [hTP] at hc
  have hTE : T i ≤ C * (B + 1) ^ eT :=
    (hT i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hTs : (T i).size ≤ C * (B + 1) ^ h :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hTE.trans (Nat.mul_le_mul_left _ hEY))
  have hin : (3 * G + 2 * C + 2) * (B + 1) ^ h + 2 * (τ.size + (T i).size) + k + 31 ≤
      (3 * G + 4 * C + k + 35) * (B + 1) ^ h := by
    have := Nat.mul_le_mul_left k hY1
    have e : (3 * G + 4 * C + k + 35) * (B + 1) ^ h = (3 * G + 2 * C + 2) * (B + 1) ^ h +
        2 * (B + 1) ^ h + 2 * (C * (B + 1) ^ h) + k * (B + 1) ^ h + 31 * (B + 1) ^ h := by ring
    omega
  have hmul : T i * ((3 * G + 2 * C + 2) * (B + 1) ^ h + 2 * (τ.size + (T i).size) + k + 31) ≤
      C * (3 * G + 4 * C + k + 35) * (B + 1) ^ D := by
    calc _ ≤ (C * (B + 1) ^ eT) * ((3 * G + 4 * C + k + 35) * (B + 1) ^ h) := Nat.mul_le_mul hTE hin
      _ = C * (3 * G + 4 * C + k + 35) * ((B + 1) ^ eT * (B + 1) ^ h) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hEYZ
  have hTc' : TP.cost (enc i) ≤ cT * (B + 1) ^ D :=
    (hTc i).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans hTZ))
  have := Nat.mul_le_mul_left G hYZ
  have := Nat.mul_le_mul_left C hYZ
  have := Nat.mul_le_mul_left k ((Nat.one_le_pow _ _ (by omega) : 1 ≤ (B + 1) ^ D))
  have := Nat.one_le_pow D (B + 1) (by omega)
  have e : iterC F cT C k * (B + 1) ^ D = cT * (B + 1) ^ D + C * (3 * G + 4 * C + k + 35) * (B + 1) ^ D +
      G * (B + 1) ^ D + C * (B + 1) ^ D + 3 * (k * (B + 1) ^ D) + 24 * (B + 1) ^ D := by
    unfold iterC; ring
  rw [e]
  have := Nat.mul_le_mul_left C hYZ
  omega

/-- The iterated family's depth program costs at most `iterC F cT C k (b + 1)^(iterD F dT eT)`. -/
theorem iter_depth_cost (TP : Prog) {cT dT k : ℕ}
    (hTP : ∀ i, TP.eval (enc i) = T i)
    (hTc : ∀ i, TP.cost (enc i) ≤ cT * ((maxIn (wires i :: enc i)).size + 1) ^ dT)
    (hk : ∀ i, (enc i).length = k) (i : ι) :
    (iterDepth k TP F.depthProg).cost (enc i) ≤
      iterC F cT C k * ((maxIn (wires i :: enc i)).size + 1) ^ iterD F dT eT := by
  set B := (maxIn (wires i :: enc i)).size
  set G := iterG F C
  set h := iterH F eT
  set D := iterD F dT eT
  have hX : 1 ≤ B + 1 := by omega
  have h1 : 1 ≤ h := Nat.mul_le_mul (le_max_right eT 1) (le_max_right F.d 1)
  have heh : eT ≤ h := (le_max_left eT 1).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hY1 : 1 ≤ (B + 1) ^ h := Nat.one_le_pow _ _ (by omega)
  have hEY : (B + 1) ^ eT ≤ (B + 1) ^ h := pow_le_pow_of_le hX heh
  have hYZ : (B + 1) ^ h ≤ (B + 1) ^ D :=
    pow_le_pow_of_le hX ((Nat.le_add_left _ _).trans (le_max_right _ _))
  have hTZ : (B + 1) ^ dT ≤ (B + 1) ^ D := pow_le_pow_of_le hX (le_max_left _ _)
  have hEYZ : (B + 1) ^ eT * (B + 1) ^ h ≤ (B + 1) ^ D := by
    rw [← pow_add]; exact pow_le_pow_of_le hX (le_max_right _ _)
  have hTE : T i ≤ C * (B + 1) ^ eT := hT i
  have hTs : (T i).size ≤ C * (B + 1) ^ h :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hTE.trans (Nat.mul_le_mul_left _ hEY))
  have hc := iterDepth_cost_le k TP F.depthProg (enc i) (hk i)
    ((2 * G + C + 1) * (B + 1) ^ h) ((T i).size + (C + 1 + G) * (B + 1) ^ h + 1)
    (fun s hs ↦ by
      rw [hTP] at hs
      have c := F.stage_depth_le hT i le_rfl s hs
      have c1 : F.depthProg.cost (enc i ++ [s]) ≤ G * (B + 1) ^ h := c.1
      have c2 : (F.depthProg.eval (enc i ++ [s])).size ≤ (C + 1 + G) * (B + 1) ^ h := c.2
      have e : (2 * G + C + 1) * (B + 1) ^ h = G * (B + 1) ^ h + (C + 1 + G) * (B + 1) ^ h := by ring
      omega)
    (by
      rw [hTP]
      have := size_sum_le ((List.range (T i)).map fun s ↦ F.depthProg.eval (enc i ++ [s]))
        ((C + 1 + G) * (B + 1) ^ h) fun x hx ↦ by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
          exact (F.stage_depth_le hT i le_rfl s (List.mem_range.mp hs)).2
      simpa using this)
  rw [hTP] at hc
  have hin : (2 * G + C + 1) * (B + 1) ^ h + ((T i).size + (C + 1 + G) * (B + 1) ^ h + 1) +
      (T i).size + k + 21 ≤ (3 * G + 4 * C + k + 35) * (B + 1) ^ h := by
    have := Nat.mul_le_mul_left k hY1
    have e : (3 * G + 4 * C + k + 35) * (B + 1) ^ h = (2 * G + C + 1) * (B + 1) ^ h +
        (C + 1 + G) * (B + 1) ^ h + 2 * (C * (B + 1) ^ h) + k * (B + 1) ^ h + 33 * (B + 1) ^ h := by
      ring
    omega
  have hmul : T i * ((2 * G + C + 1) * (B + 1) ^ h + ((T i).size + (C + 1 + G) * (B + 1) ^ h + 1) +
      (T i).size + k + 21) ≤ C * (3 * G + 4 * C + k + 35) * (B + 1) ^ D := by
    calc _ ≤ (C * (B + 1) ^ eT) * ((3 * G + 4 * C + k + 35) * (B + 1) ^ h) := Nat.mul_le_mul hTE hin
      _ = C * (3 * G + 4 * C + k + 35) * ((B + 1) ^ eT * (B + 1) ^ h) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hEYZ
  have hTc' : TP.cost (enc i) ≤ cT * (B + 1) ^ D := (hTc i).trans (Nat.mul_le_mul_left _ hTZ)
  have := Nat.mul_le_mul_left k ((Nat.one_le_pow _ _ (by omega) : 1 ≤ (B + 1) ^ D))
  have := Nat.one_le_pow D (B + 1) (by omega)
  have e : iterC F cT C k * (B + 1) ^ D = cT * (B + 1) ^ D + C * (3 * G + 4 * C + k + 35) * (B + 1) ^ D +
      G * (B + 1) ^ D + C * (B + 1) ^ D + 3 * (k * (B + 1) ^ D) + 24 * (B + 1) ^ D := by
    unfold iterC; ring
  rw [e]
  omega

/-- Stages `0, …, T i − 1` of a uniform stage family, with a program `TP` for the count `T i`,
    form a uniform family with parameters `enc i`. -/
def iter (TP : Prog) (cT dT k : ℕ) (hTP : ∀ i, TP.eval (enc i) = T i)
    (hTc : ∀ i, TP.cost (enc i) ≤ cT * ((maxIn (wires i :: enc i)).size + 1) ^ dT)
    (hk : ∀ i, (enc i).length = k) :
    Family wires (fun i ↦ Layered.iter (L i) (T i)) enc where
  partnerProg := iterPartner k TP F.depthProg F.partnerProg
  depthProg := iterDepth k TP F.depthProg
  c := iterC F cT C k
  d := iterD F dT eT
  partner_eval i w τ := by
    rw [iterPartner_eval _ _ _ _ _ (hk i), hTP, Layered.partner_iter,
      locStep_iterate_congr τ (T i) (D' := fun s ↦ (L i s).layers.length)
        fun s hs ↦ F.depth_eval ⟨(i, s), hs⟩]
    have inv := locStep_iterate_inv (fun s ↦ (L i s).layers.length) τ (T i)
    generalize (locStep fun s ↦ (L i s).layers.length)^[T i] (0, τ, 0) = x at inv ⊢
    obtain ⟨s, r, f⟩ := x
    obtain ⟨-, -, hf⟩ := inv
    unfold iterOut locRes
    by_cases h0 : f = 0
    · simp [h0, encodeWire]
    · simp only [h0, ne_eq, not_false_eq_true, ite_true, ite_false]
      rw [show enc i ++ [f - 1, w.val, r] = enc i ++ [f - 1] ++ [w.val, r] by simp,
        F.partner_eval ⟨(i, f - 1), by simp only at hf ⊢; omega⟩ w r]
      rfl
  depth_eval i := by
    rw [iterDepth_eval _ _ _ _ (hk i), hTP, Layered.length_iter]
    congr 1
    exact List.map_congr_left fun s hs ↦ F.depth_eval ⟨(i, s), List.mem_range.mp hs⟩
  partner_cost i w τ := F.iter_partner_cost hT TP hTP hTc hk i w τ
  depth_cost i := F.iter_depth_cost hT TP hTP hTc hk i

end Family

end Uniform

end
