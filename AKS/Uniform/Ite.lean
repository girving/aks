module
/-
  # Choosing Between Two Uniform Families

  `Family.ite`: given a predicate `sel` on the index, a uniform family `F₁` on the indices where
  it holds and `F₂` on the others, on the same wires and parameters, and a selector program that
  computes `sel` (as `1` or `0`) from the parameters at polylog cost, the networks
  `if sel i then N₁ i else N₂ i` form a uniform family. Both programs first run the selector,
  then call the chosen family's program.
-/

public import AKS.Uniform.Recode

@[expose] public section

namespace Uniform

variable {ι : Type*} {wires : ι → ℕ} {enc : ι → List ℕ}

/-- `Family.ite`'s network: `N₁` where `sel` holds, `N₂` elsewhere. -/
def iteNet (sel : ι → Prop) [DecidablePred sel]
    (N₁ : (j : {i // sel i}) → Layered (wires j.1)) (N₂ : (j : {i // ¬sel i}) → Layered (wires j.1))
    (i : ι) : Layered (wires i) :=
  if h : sel i then N₁ ⟨i, h⟩ else N₂ ⟨i, h⟩

/-- Run the selector into register `r`, then call `P₁` if it is nonzero and `P₂` if not, both on
    registers `0, …, a - 1`. -/
def iteProg (S : Prog) (k r a : ℕ) (P₁ P₂ : Prog) : Prog :=
  .seq (.call S (regs (List.range k)) r)
    (.ite (.reg r) (.call P₁ (regs (List.range a)) 0) (.call P₂ (regs (List.range a)) 0))

/-- `iteProg` on a store whose registers below `k` hold `e` and below `a` hold `xs`. -/
theorem iteProg_run (S P₁ P₂ : Prog) (k r a : ℕ) (hr : a ≤ r) (s : Store) (e xs : List ℕ)
    (he : (List.range k).map s = e) (hxs : (List.range a).map s = xs) :
    ((iteProg S k r a P₁ P₂).run s).1 0 = (if S.eval e ≠ 0 then P₁.eval xs else P₂.eval xs) ∧
    ((iteProg S k r a P₁ P₂).run s).2 =
      S.cost e + k + 1 + (if S.eval e ≠ 0 then P₁.cost xs else P₂.cost xs) + a + 3 := by
  have hu : (List.range a).map (Function.update s r (S.eval e)) = xs := by
    rw [map_range_update _ _ _ _ hr, hxs]
  simp only [iteProg, Prog.run_seq, Prog.run_call', regs_val, regs_cost, List.length_range, he,
    Prog.run_ite, Expr.val, Function.update_self, hu, Expr.cost]
  by_cases h : S.eval e ≠ 0
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, Function.update_self]
    exact ⟨trivial, by omega⟩
  · simp only [h, ↓reduceIte, Function.update_self]
    exact ⟨trivial, by omega⟩

/-- Two uniform families, chosen between by a selector program, form a uniform family. -/
def Family.ite (sel : ι → Prop) [DecidablePred sel]
    {N₁ : (j : {i // sel i}) → Layered (wires j.1)} {N₂ : (j : {i // ¬sel i}) → Layered (wires j.1)}
    (F₁ : Family (fun j : {i // sel i} ↦ wires j.1) N₁ (fun j ↦ enc j.1))
    (F₂ : Family (fun j : {i // ¬sel i} ↦ wires j.1) N₂ (fun j ↦ enc j.1))
    (k : ℕ) (hk : ∀ i, (enc i).length = k)
    (S : Prog) (S_eval : ∀ i, S.eval (enc i) = if sel i then 1 else 0) (cs ds : ℕ)
    (S_cost : ∀ i, S.cost (enc i) ≤ cs * ((maxIn (wires i :: enc i)).size + 1) ^ ds) :
    Family wires (iteNet sel N₁ N₂) enc where
  partnerProg := iteProg S k (k + 2) (k + 2) F₁.partnerProg F₂.partnerProg
  depthProg := iteProg S k k k F₁.depthProg F₂.depthProg
  c := cs + F₁.c + F₂.c + 2 * k + 8
  d := max ds (max F₁.d F₂.d)
  partner_eval i w τ := by
    have hki := hk i
    subst hki
    obtain ⟨h, -⟩ := iteProg_run S F₁.partnerProg F₂.partnerProg (enc i).length
      ((enc i).length + 2) ((enc i).length + 2) le_rfl (Store.ofList (enc i ++ [w.val, τ]))
      (enc i) (enc i ++ [w.val, τ]) (map_range_take' _ _)
      (by rw [map_range_ofList _ _ (by simp), List.take_of_length_le (by simp)])
    show ((iteProg _ _ _ _ _ _).run _).1 0 = _
    rw [h, S_eval]
    unfold iteNet
    by_cases hs : sel i
    · simp only [hs, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceDIte]
      exact F₁.partner_eval ⟨i, hs⟩ w τ
    · simp only [hs, ↓reduceIte, ne_eq, not_true_eq_false, ↓reduceDIte]
      exact F₂.partner_eval ⟨i, hs⟩ w τ
  depth_eval i := by
    have hki := hk i
    subst hki
    have he : (List.range (enc i).length).map (Store.ofList (enc i)) = enc i := by
      rw [map_range_ofList _ _ le_rfl, List.take_length]
    obtain ⟨h, -⟩ := iteProg_run S F₁.depthProg F₂.depthProg (enc i).length (enc i).length
      (enc i).length le_rfl (Store.ofList (enc i)) (enc i) (enc i) he he
    show ((iteProg _ _ _ _ _ _).run _).1 0 = _
    rw [h, S_eval]
    unfold iteNet
    by_cases hs : sel i
    · simp only [hs, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceDIte]
      exact F₁.depth_eval ⟨i, hs⟩
    · simp only [hs, ↓reduceIte, ne_eq, not_true_eq_false, ↓reduceDIte]
      exact F₂.depth_eval ⟨i, hs⟩
  partner_cost i w τ := by
    have hki := hk i
    subst hki
    obtain ⟨-, h⟩ := iteProg_run S F₁.partnerProg F₂.partnerProg (enc i).length
      ((enc i).length + 2) ((enc i).length + 2) le_rfl (Store.ofList (enc i ++ [w.val, τ]))
      (enc i) (enc i ++ [w.val, τ]) (map_range_take' _ _)
      (by rw [map_range_ofList _ _ (by simp), List.take_of_length_le (by simp)])
    show ((iteProg _ _ _ _ _ _).run _).2 ≤ _
    rw [h, S_eval]
    set B := (maxIn (wires i :: enc i ++ [w.val, τ])).size
    set D := max ds (max F₁.d F₂.d)
    have hX1 : 1 ≤ (B + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    have hpow : ∀ {e}, e ≤ D → (B + 1) ^ e ≤ (B + 1) ^ D :=
      fun h ↦ Nat.pow_le_pow_right (by omega) h
    have hS : S.cost (enc i) ≤ cs * (B + 1) ^ D :=
      (S_cost i).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.add_le_add_right
        (size_maxIn_mono fun x hx ↦ by
          simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto) 1) _).trans
        (hpow (le_max_left _ _))))
    have hk1 : 2 * (enc i).length + 8 ≤ (2 * (enc i).length + 8) * (B + 1) ^ D :=
      Nat.le_mul_of_pos_right _ hX1
    have e : (cs + F₁.c + F₂.c + 2 * (enc i).length + 8) * (B + 1) ^ D =
        cs * (B + 1) ^ D + F₁.c * (B + 1) ^ D + F₂.c * (B + 1) ^ D +
          (2 * (enc i).length + 8) * (B + 1) ^ D := by ring
    rw [e]
    by_cases hs : sel i
    · have h1 : F₁.partnerProg.cost (enc i ++ [w.val, τ]) ≤ F₁.c * (B + 1) ^ D :=
        (F₁.partner_cost ⟨i, hs⟩ w τ).trans (Nat.mul_le_mul_left _ (hpow (by omega)))
      simp only [hs, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      omega
    · have h1 : F₂.partnerProg.cost (enc i ++ [w.val, τ]) ≤ F₂.c * (B + 1) ^ D :=
        (F₂.partner_cost ⟨i, hs⟩ w τ).trans (Nat.mul_le_mul_left _ (hpow (by omega)))
      simp only [hs, ↓reduceIte, ne_eq, not_true_eq_false]
      omega
  depth_cost i := by
    have hki := hk i
    subst hki
    have he : (List.range (enc i).length).map (Store.ofList (enc i)) = enc i := by
      rw [map_range_ofList _ _ le_rfl, List.take_length]
    obtain ⟨-, h⟩ := iteProg_run S F₁.depthProg F₂.depthProg (enc i).length (enc i).length
      (enc i).length le_rfl (Store.ofList (enc i)) (enc i) (enc i) he he
    show ((iteProg _ _ _ _ _ _).run _).2 ≤ _
    rw [h, S_eval]
    set B := (maxIn (wires i :: enc i)).size
    set D := max ds (max F₁.d F₂.d)
    have hX1 : 1 ≤ (B + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    have hpow : ∀ {e}, e ≤ D → (B + 1) ^ e ≤ (B + 1) ^ D :=
      fun h ↦ Nat.pow_le_pow_right (by omega) h
    have hS : S.cost (enc i) ≤ cs * (B + 1) ^ D :=
      (S_cost i).trans (Nat.mul_le_mul_left _ (hpow (le_max_left _ _)))
    have hk1 : 2 * (enc i).length + 8 ≤ (2 * (enc i).length + 8) * (B + 1) ^ D :=
      Nat.le_mul_of_pos_right _ hX1
    have e : (cs + F₁.c + F₂.c + 2 * (enc i).length + 8) * (B + 1) ^ D =
        cs * (B + 1) ^ D + F₁.c * (B + 1) ^ D + F₂.c * (B + 1) ^ D +
          (2 * (enc i).length + 8) * (B + 1) ^ D := by ring
    rw [e]
    by_cases hs : sel i
    · have h1 : F₁.depthProg.cost (enc i) ≤ F₁.c * (B + 1) ^ D :=
        (F₁.depth_cost ⟨i, hs⟩).trans (Nat.mul_le_mul_left _ (hpow (by omega)))
      simp only [hs, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      omega
    · have h1 : F₂.depthProg.cost (enc i) ≤ F₂.c * (B + 1) ^ D :=
        (F₂.depth_cost ⟨i, hs⟩).trans (Nat.mul_le_mul_left _ (hpow (by omega)))
      simp only [hs, ↓reduceIte, ne_eq, not_true_eq_false]
      omega

end Uniform

end
