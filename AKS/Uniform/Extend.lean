module
/-
  # Re-indexing a Uniform Family and Adding Parameters

  `Family.comap`: a uniform family re-indexed along `f : ι' → ι`. `Family.extend`: the same
  family with extra parameters after its own, which its programs ignore; components that share an
  index then share their parameter list.
-/
public import AKS.Uniform.Append

@[expose] public section

namespace Uniform

variable {ι : Type*} {wires : ι → ℕ} {N : (i : ι) → Layered (wires i)} {enc : ι → List ℕ}

/-- A uniform family re-indexed along `f`. -/
def Family.comap {ι' : Type*} (F : Family wires N enc) (f : ι' → ι) :
    Family (fun i ↦ wires (f i)) (fun i ↦ N (f i)) (fun i ↦ enc (f i)) where
  partnerProg := F.partnerProg
  depthProg := F.depthProg
  c := F.c
  d := F.d
  partner_eval i := F.partner_eval (f i)
  depth_eval i := F.depth_eval (f i)
  partner_cost i := F.partner_cost (f i)
  depth_cost i := F.depth_cost (f i)

theorem ofList_append_three (e x : List ℕ) (w τ : ℕ) :
    Store.ofList (e ++ x ++ [w, τ]) (e.length + x.length) = w ∧
      Store.ofList (e ++ x ++ [w, τ]) (e.length + x.length + 1) = τ := by
  unfold Store.ofList
  constructor
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp

theorem map_range_take (e x : List ℕ) (w τ : ℕ) :
    (List.range e.length).map (Store.ofList (e ++ x ++ [w, τ])) = e := by
  rw [map_range_ofList _ _ (by simp)]
  simp

theorem map_range_take' (e x : List ℕ) :
    (List.range e.length).map (Store.ofList (e ++ x)) = e := by
  rw [map_range_ofList _ _ (by simp)]
  simp

/-- The family with parameters `enc i ++ x i`: its programs pass on only `enc i`. -/
def Family.extend (F : Family wires N enc) (x : ι → List ℕ) (k m : ℕ)
    (hk : ∀ i, (enc i).length = k) (hm : ∀ i, (x i).length = m) :
    Family wires N (fun i ↦ enc i ++ x i) where
  partnerProg := .call F.partnerProg (regs (List.range k ++ [k + m, k + m + 1])) 0
  depthProg := .call F.depthProg (regs (List.range k)) 0
  c := F.c + k + 3
  d := F.d
  partner_eval i w τ := by
    have hki := hk i
    have hmi := hm i
    subst hki hmi
    have h := ofList_append_three (enc i) (x i) w.val τ
    show ((Prog.call F.partnerProg _ 0).run _).1 0 = _
    rw [Prog.run_call']
    dsimp only
    rw [Function.update_self, regs_val, List.map_append, map_range_take]
    simp only [List.map_cons, List.map_nil, h.1, h.2]
    exact F.partner_eval i w τ
  depth_eval i := by
    have hki := hk i
    subst hki
    show ((Prog.call F.depthProg _ 0).run _).1 0 = _
    rw [Prog.run_call']
    dsimp only
    rw [Function.update_self, regs_val, map_range_take']
    exact F.depth_eval i
  partner_cost i w τ := by
    have hki := hk i
    have hmi := hm i
    subst hki hmi
    have h := ofList_append_three (enc i) (x i) w.val τ
    show ((Prog.call F.partnerProg _ 0).run _).2 ≤
      (F.c + (enc i).length + 3) * ((maxIn (wires i :: (enc i ++ x i) ++ [w.val, τ])).size + 1) ^ F.d
    rw [Prog.run_call, regs_cost, regs_val, List.map_append, map_range_take]
    simp only [List.map_cons, List.map_nil, h.1, h.2, List.length_append, List.length_range,
      List.length_cons, List.length_nil]
    set b := (maxIn (wires i :: (enc i ++ x i) ++ [w.val, τ])).size
    have hb : (maxIn (wires i :: enc i ++ [w.val, τ])).size ≤ b :=
      size_maxIn_mono fun y hy ↦ by simp only [List.mem_cons, List.mem_append] at hy ⊢; tauto
    have h1 : F.partnerProg.cost (enc i ++ [w.val, τ]) ≤ F.c * (b + 1) ^ F.d :=
      (F.partner_cost i w τ).trans
        (Nat.mul_le_mul_left F.c (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) F.d))
    have hX : 1 ≤ (b + 1) ^ F.d := Nat.one_le_pow _ _ (by omega)
    have h2 : (enc i).length + 3 ≤ ((enc i).length + 3) * (b + 1) ^ F.d :=
      Nat.le_mul_of_pos_right _ hX
    have e : (F.c + (enc i).length + 3) * (b + 1) ^ F.d =
        F.c * (b + 1) ^ F.d + ((enc i).length + 3) * (b + 1) ^ F.d := by ring
    change F.partnerProg.cost (enc i ++ [w.val, τ]) + _ + 1 ≤ _
    omega
  depth_cost i := by
    have hki := hk i
    subst hki
    show ((Prog.call F.depthProg _ 0).run _).2 ≤
      (F.c + (enc i).length + 3) * ((maxIn (wires i :: (enc i ++ x i))).size + 1) ^ F.d
    rw [Prog.run_call, regs_cost, regs_val, map_range_take']
    simp only [List.length_range]
    set b := (maxIn (wires i :: (enc i ++ x i))).size
    have hb : (maxIn (wires i :: enc i)).size ≤ b :=
      size_maxIn_mono fun y hy ↦ by simp only [List.mem_cons, List.mem_append] at hy ⊢; tauto
    have h1 : F.depthProg.cost (enc i) ≤ F.c * (b + 1) ^ F.d :=
      (F.depth_cost i).trans
        (Nat.mul_le_mul_left F.c (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) F.d))
    have hX : 1 ≤ (b + 1) ^ F.d := Nat.one_le_pow _ _ (by omega)
    have h2 : (enc i).length + 3 ≤ ((enc i).length + 3) * (b + 1) ^ F.d :=
      Nat.le_mul_of_pos_right _ hX
    have e : (F.c + (enc i).length + 3) * (b + 1) ^ F.d =
        F.c * (b + 1) ^ F.d + ((enc i).length + 3) * (b + 1) ^ F.d := by ring
    change F.depthProg.cost (enc i) + _ + 1 ≤ _
    omega

end Uniform

end
