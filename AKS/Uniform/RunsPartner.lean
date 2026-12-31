module
/-
  # The Run Merger's Partners

  The placement after `τ` layers, `mergerPlace`, is the network run on the labels. Layer `τ`
  of `mergerLayered` pairs physical row `r` with the label at slot `u ^^^ mergeMask τ`, where `u`
  is the slot holding label `r` (`mergerLayered_partner_eq`). Both are arithmetic:
  - labels compare with a threshold `t < R` by `stateBit` (`mergerPlace_gt`);
  - the slot holding label `r` follows `r` through the layers, each step one comparison
    (`posVal`, `mergerPlace_posVal`).
-/

public import AKS.Uniform.RunsLevels

@[expose] public section

namespace Uniform

theorem placeLayers_partner {m n : ℕ} :
    ∀ (Ls : List (Layer m)) (g : Fin m → Fin n) (hg : Function.Injective g) (τ : ℕ) (r : Fin n),
      ((placeLayers Ls g hg)[τ]?).bind (fun L ↦ L.partner r) =
        (Ls[τ]?).bind fun L ↦ (invFind ((Ls.take τ).foldl (fun v L ↦ L.apply v) g) r).bind
          fun u ↦ (L.partner u).map ((Ls.take τ).foldl (fun v L ↦ L.apply v) g)
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, 0, _ => rfl
  | _ :: Ls, _, _, τ + 1, r => placeLayers_partner Ls _ _ τ r

variable {D R a l : ℕ}

/-- The placement after `τ` layers: the network run on the labels. -/
def mergerPlace (D R a l τ : ℕ) : Fin (2 ^ (a + l)) → Fin (R + 2 ^ (a + l)) :=
  applyMasks (a + l) ((runsMasks a l).take τ) (slotRow D R a l)

theorem applyMasks_injective {k n : ℕ} {g : Fin (2 ^ k) → Fin n} (hg : Function.Injective g) :
    ∀ ms : List ℕ, Function.Injective (applyMasks k ms g)
  | [] => hg
  | m :: ms => by
    rw [applyMasks_cons]
    exact applyMasks_injective (Layer.apply_injective hg) ms

theorem mergerPlace_injective (τ : ℕ) : Function.Injective (mergerPlace D R a l τ) :=
  applyMasks_injective slotRow_injective _

theorem mergerLayered_partner (τ : ℕ) (r : Fin R) :
    (mergerLayered D R a l).partner τ r =
      ((runsMasks a l)[τ]?).bind fun m ↦
        (invFind (mergerPlace D R a l τ) (Fin.castLE (Nat.le_add_right _ _) r)).bind fun u ↦
          ((Layer.xor (a + l) m).partner u).bind fun v ↦ belowPartner R (mergerPlace D R a l τ v) := by
  unfold mergerLayered
  rw [Layered.partner_restrict]
  have e : ((runsLayered a l).layers.take τ).foldl (fun v L ↦ L.apply v) (slotRow D R a l) =
      mergerPlace D R a l τ := by
    simp only [runsLayered, mergerPlace, applyMasks, ← List.map_take, List.foldl_map]
  simp only [Layered.partner, Layered.place]
  rw [placeLayers_partner, e]
  simp only [runsLayered, List.getElem?_map]
  cases (runsMasks a l)[τ]? with
  | none => rfl
  | some m =>
    simp only [Option.bind_some, Option.map_some]
    cases invFind (mergerPlace D R a l τ) (Fin.castLE _ r) with
    | none => rfl
    | some u =>
      simp only [Option.bind_some]
      cases (Layer.xor (a + l) m).partner u <;> rfl

/-! **Masks and stages** -/

theorem length_runsMasks (a l : ℕ) : (runsMasks a l).length = tri (a + l) - tri a := by
  have := congrArg List.length (sortMasks_add a l)
  rw [List.length_append, length_sortMasks_tri, length_sortMasks_tri] at this
  omega

/-- The mask of layer `τ` of the run merger. -/
def mergeMask (a l τ : ℕ) : ℕ :=
  bitMask (stage (a + l) (tri a + τ)) (tri a + τ - tri (stage (a + l) (tri a + τ)))

theorem tri_mono' {i j : ℕ} (h : i ≤ j) : tri i ≤ tri j := tri_mono h

theorem stage_facts {τ : ℕ} (hτ : τ < (runsMasks a l).length) :
    a ≤ stage (a + l) (tri a + τ) ∧ stage (a + l) (tri a + τ) < a + l ∧
      tri a + τ - tri (stage (a + l) (tri a + τ)) ≤ stage (a + l) (tri a + τ) ∧
      tri (stage (a + l) (tri a + τ)) ≤ tri a + τ := by
  rw [length_runsMasks] at hτ
  have hle := tri_stage_le (a + l) (tri a + τ)
  have ha : tri a ≤ tri (a + l) := tri_mono (by omega)
  have hg : stage (a + l) (tri a + τ) < a + l := by
    rcases Nat.lt_or_ge (stage (a + l) (tri a + τ)) (a + l) with h | h
    · exact h
    · have := stage_le (a + l) (tri a + τ)
      rw [show stage (a + l) (tri a + τ) = a + l by omega] at hle
      omega
  have hs := lt_tri_stage_succ hg
  rw [tri_succ] at hs
  exact ⟨Nat.le_findGreatest (by omega) (by omega), hg, by omega, hle⟩

theorem getElem?_runsMasks {τ : ℕ} (hτ : τ < (runsMasks a l).length) :
    (runsMasks a l)[τ]? = some (mergeMask a l τ) := by
  obtain ⟨-, hg, hr, hle⟩ := stage_facts hτ
  have := getElem?_sortMasks hg hr
  rw [show tri (stage (a + l) (tri a + τ)) + (tri a + τ - tri (stage (a + l) (tri a + τ))) =
    tri a + τ by omega, sortMasks_add, List.getElem?_append_right (by rw [length_sortMasks_tri]; omega),
    length_sortMasks_tri, Nat.add_sub_cancel_left] at this
  exact this

theorem mergeMask_pos (a l τ : ℕ) : 0 < mergeMask a l τ := by
  unfold mergeMask bitMask
  split_ifs
  · have : 2 ≤ 2 ^ (stage (a + l) (tri a + τ) + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · positivity

theorem mergeMask_lt {τ : ℕ} (hτ : τ < (runsMasks a l).length) : mergeMask a l τ < 2 ^ (a + l) :=
  runsMasks_lt (List.mem_of_getElem? (getElem?_runsMasks hτ))

/-! **States** -/

/-- Whether the label at slot `s` after `τ` layers exceeds `t`. -/
def stateBit (D t a l τ s : ℕ) : Bool :=
  if tri a + τ - tri (stage (a + l) (tri a + τ)) = 0 then
    sortedBit D t a (stage (a + l) (tri a + τ) - a) s
  else midBit D t a (stage (a + l) (tri a + τ) - a) (tri a + τ - tri (stage (a + l) (tri a + τ))) s

theorem mergerPlace_gt {t : ℕ} (hR : R ≤ D * 2 ^ a) (ht : t < R) {τ : ℕ}
    (hτ : τ < (runsMasks a l).length) (x : Fin (2 ^ (a + l))) :
    decide (t < (mergerPlace D R a l τ x).val) = stateBit D t a l τ x.val := by
  obtain ⟨ha, hg, hr, hle⟩ := stage_facts hτ
  have hφ : Monotone fun y : Fin (R + 2 ^ (a + l)) ↦ decide (t < y.val) := by
    intro y z h
    by_cases hy : t < y.val
    · have hz : t < z.val := Nat.lt_of_lt_of_le hy h
      simp [hy, hz]
    · simp [hy]
  have e1 := congrFun (applyMasks_comp hφ ((runsMasks a l).take τ) (slotRow D R a l)) x
  have hlen : (runsMasks a (stage (a + l) (tri a + τ) - a)).length +
      (tri a + τ - tri (stage (a + l) (tri a + τ))) = τ := by
    rw [length_runsMasks, show a + (stage (a + l) (tri a + τ) - a) = stage (a + l) (tri a + τ) by omega]
    have := tri_mono' ha
    omega
  have e2 := applyMasks_take (l := l) hR ht (j := stage (a + l) (tri a + τ) - a) (by omega)
    (e := tri a + τ - tri (stage (a + l) (tri a + τ))) (by omega)
  rw [hlen] at e2
  unfold mergerPlace stateBit
  refine e1.trans ?_
  rw [show ((fun y : Fin (R + 2 ^ (a + l)) ↦ decide (t < y.val)) ∘ slotRow D R a l) =
    fun x ↦ decide (t < (slotRow D R a l x).val) from rfl, e2]

/-! **Following a label** -/

/-- One comparison: a label at `u` meets the label at `v`. If the label at `u` is `r` and the
comparison puts the smaller label first, the label `r` ends up at the slot chosen here: `u` if it
stays, else `v`. `b₁` says the label at `v` exceeds `r`, `b₀` that it exceeds `r - 1`. -/
theorem step_core {n N : ℕ} {P Q : Fin n → Fin N} (hP : Function.Injective P) {u v : Fin n}
    (huv : u ≠ v) {r : ℕ} (hu : (P u).val = r)
    (hQu : Q u = if u.val < v.val then min (P u) (P v) else max (P u) (P v))
    (hQv : Q v = if v.val < u.val then min (P v) (P u) else max (P v) (P u))
    {b₁ b₀ : Bool} (h₁ : b₁ = decide (r < (P v).val)) (h₀ : 0 < r → b₀ = decide (r - 1 < (P v).val)) :
    Q (if (if u.val < v.val then b₁ else (decide (0 < r) && !b₀)) then u else v) = P u := by
  have hne : P v ≠ P u := fun e ↦ huv (hP e).symm
  have hne' : (P v).val ≠ r := fun e ↦ hne (Fin.ext (e.trans hu.symm))
  have hvu : u.val < v.val ∨ v.val < u.val := by
    rcases Nat.lt_trichotomy u.val v.val with h | h | h
    · exact Or.inl h
    · exact absurd (Fin.ext h) huv
    · exact Or.inr h
  rcases hvu with h | h
  · have h' : ¬ v.val < u.val := by omega
    simp only [h, ↓reduceIte] at hQu ⊢
    simp only [h', ↓reduceIte] at hQv
    subst h₁
    by_cases hr : r < (P v).val
    · simp only [hr, decide_true, ↓reduceIte, hQu]
      exact min_eq_left (le_of_lt (Fin.lt_def.mpr (by omega)))
    · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, hQv]
      exact max_eq_right (le_of_lt (Fin.lt_def.mpr (by omega)))
  · have h' : ¬ u.val < v.val := by omega
    simp only [h', ↓reduceIte] at hQu ⊢
    simp only [h, ↓reduceIte] at hQv
    by_cases hr : 0 < r ∧ (P v).val ≤ r - 1
    · have hb : b₀ = false := by rw [h₀ hr.1]; simp only [decide_eq_false_iff_not]; omega
      simp only [hr.1, decide_true, hb, Bool.not_false, Bool.and_self, ↓reduceIte, hQu]
      exact max_eq_left (le_of_lt (Fin.lt_def.mpr (by omega)))
    · have hgt : r < (P v).val := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · omega
        · omega
      have hc : (decide (0 < r) && !b₀) = false := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · simp [h0]
        · rw [h₀ h0]; simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]; omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hQv]
      exact min_eq_right (le_of_lt (Fin.lt_def.mpr (by omega)))

/-- The slot holding label `r` before the first layer. -/
def posStart (D a r : ℕ) : ℕ := r % D * 2 ^ a + r / D

/-- Layer `τ` moves the label `r` at slot `u` to the slot returned. -/
def posStep (D a l r τ u : ℕ) : ℕ :=
  if (if u < u ^^^ mergeMask a l τ then stateBit D r a l τ (u ^^^ mergeMask a l τ)
      else (decide (0 < r) && !stateBit D (r - 1) a l τ (u ^^^ mergeMask a l τ))) then u
  else u ^^^ mergeMask a l τ

/-- The slot holding label `r` after `τ` layers. -/
def posVal (D a l r : ℕ) : ℕ → ℕ
  | 0 => posStart D a r
  | τ + 1 => posStep D a l r τ (posVal D a l r τ)

theorem mergerPlace_zero : mergerPlace D R a l 0 = slotRow D R a l := rfl

theorem mergerPlace_succ {τ : ℕ} (hτ : τ < (runsMasks a l).length) :
    mergerPlace D R a l (τ + 1) = (Layer.xor (a + l) (mergeMask a l τ)).apply (mergerPlace D R a l τ) := by
  unfold mergerPlace
  rw [List.take_add_one, getElem?_runsMasks hτ, Option.toList_some, applyMasks_append]
  rfl

theorem xor_ne_self {u m : ℕ} (hm : 0 < m) : u ^^^ m ≠ u := by
  intro h
  have := congrArg (u ^^^ ·) h
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
  omega

theorem posStart_slot (hD : D ≤ 2 ^ l) (hR : R ≤ D * 2 ^ a) {r : ℕ} (hr : r < R) :
    ∃ h : posStart D a r < 2 ^ (a + l),
      slotRow D R a l ⟨posStart D a r, h⟩ = Fin.castLE (Nat.le_add_right _ _) (⟨r, hr⟩ : Fin R) := by
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; simp at hR; omega
    · exact h
  have hq : r / D < 2 ^ a := (Nat.div_lt_iff_lt_mul hD0).mpr (by rw [Nat.mul_comm]; omega)
  have hm : r % D < D := Nat.mod_lt _ hD0
  have hp : 0 < 2 ^ a := by positivity
  have hlt : posStart D a r < 2 ^ (a + l) := by
    unfold posStart
    calc r % D * 2 ^ a + r / D < (r % D + 1) * 2 ^ a := by rw [Nat.add_mul]; omega
      _ ≤ D * 2 ^ a := Nat.mul_le_mul_right _ hm
      _ ≤ 2 ^ l * 2 ^ a := Nat.mul_le_mul_right _ hD
      _ = 2 ^ (a + l) := by rw [Nat.pow_add, Nat.mul_comm]
  refine ⟨hlt, ?_⟩
  have e1 : posStart D a r / 2 ^ a = r % D := by
    unfold posStart; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hq]; simp
  have e2 : posStart D a r % 2 ^ a = r / D := by
    unfold posStart; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have hrow : r % D + D * (r / D) = r := Nat.mod_add_div r D
  apply Fin.ext
  rw [slotRow_val _ (by simp only [e1, e2]; omega)]
  simp only [e1, e2, Fin.val_castLE]
  exact hrow

theorem mergerPlace_posVal (hD : D ≤ 2 ^ l) (hR : R ≤ D * 2 ^ a) {r : ℕ} (hr : r < R) :
    ∀ τ ≤ (runsMasks a l).length, ∃ h : posVal D a l r τ < 2 ^ (a + l),
      mergerPlace D R a l τ ⟨posVal D a l r τ, h⟩ = Fin.castLE (Nat.le_add_right _ _) (⟨r, hr⟩ : Fin R)
  | 0, _ => posStart_slot hD hR hr
  | τ + 1, hτ => by
    obtain ⟨hu, ih⟩ := mergerPlace_posVal hD hR hr τ (by omega)
    have hτ' : τ < (runsMasks a l).length := by omega
    have hm : 0 < mergeMask a l τ ∧ mergeMask a l τ < 2 ^ (a + l) :=
      ⟨mergeMask_pos a l τ, mergeMask_lt hτ'⟩
    set u : Fin (2 ^ (a + l)) := ⟨posVal D a l r τ, hu⟩ with hu_def
    set v : Fin (2 ^ (a + l)) := ⟨u.val ^^^ mergeMask a l τ, Nat.xor_lt_two_pow u.isLt hm.2⟩ with hv_def
    have huv : u ≠ v := fun e ↦ xor_ne_self hm.1 (congrArg Fin.val e).symm
    have hvx : v.val ^^^ mergeMask a l τ = u.val := xor_xor_cancel _ _
    have hQu := Layer.xor_apply hm (mergerPlace D R a l τ) u
    have hQv := Layer.xor_apply hm (mergerPlace D R a l τ) v
    rw [← mergerPlace_succ hτ'] at hQu hQv
    have hv' : (⟨v.val ^^^ mergeMask a l τ, Nat.xor_lt_two_pow v.isLt hm.2⟩ : Fin (2 ^ (a + l))) = u :=
      Fin.ext hvx
    rw [hv'] at hQv
    simp only [hvx] at hQv
    have core := step_core (Q := mergerPlace D R a l (τ + 1)) (mergerPlace_injective τ) huv
      (r := r) (by rw [ih]; rfl) hQu hQv (b₁ := stateBit D r a l τ v.val)
      (b₀ := stateBit D (r - 1) a l τ v.val) (mergerPlace_gt hR hr hτ' v).symm
      (fun h0 ↦ (mergerPlace_gt hR (by omega) hτ' v).symm)
    rw [ih] at core
    have hval : posVal D a l r (τ + 1) =
        (if (if u.val < v.val then stateBit D r a l τ v.val
          else (decide (0 < r) && !stateBit D (r - 1) a l τ v.val)) then u else v).val := by
      show posStep D a l r τ (posVal D a l r τ) = _
      unfold posStep
      split_ifs <;> rfl
    refine ⟨hval ▸ Fin.isLt _, ?_⟩
    rw [← core]
    congr 1
    exact Fin.ext hval

/-- The partner of row `r` at layer `τ`: the label at the slot across from `r`'s, unless padding. -/
theorem mergerLayered_partner_eq (hD : D ≤ 2 ^ l) (hR : R ≤ D * 2 ^ a) (τ : ℕ) (r : Fin R) :
    (mergerLayered D R a l).partner τ r =
      if hτ : τ < (runsMasks a l).length then
        belowPartner R (mergerPlace D R a l τ
          ⟨posVal D a l r τ ^^^ mergeMask a l τ, Nat.xor_lt_two_pow
            (mergerPlace_posVal hD hR r.isLt τ hτ.le).1 (mergeMask_lt hτ)⟩)
      else none := by
  rw [mergerLayered_partner]
  split_ifs with hτ
  · obtain ⟨hu, e⟩ := mergerPlace_posVal hD hR r.isLt τ hτ.le
    have hm : 0 < mergeMask a l τ ∧ mergeMask a l τ < 2 ^ (a + l) :=
      ⟨mergeMask_pos a l τ, mergeMask_lt hτ⟩
    rw [getElem?_runsMasks hτ, Option.bind_some,
      (invFind_eq_some (mergerPlace_injective τ)).mpr e, Option.bind_some,
      Layer.xor_partner_of hm, Option.bind_some]
  · rw [List.getElem?_eq_none (by omega), Option.bind_none]

end Uniform

end
