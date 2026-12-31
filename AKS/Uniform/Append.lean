module
/-
  # Sequential Composition of Uniform Families

  Running `N₁ i` and then `N₂ i` is a uniform family when both are (`Family.append`). The
  partner program computes `N₁`'s depth and asks `N₁` or, past it, `N₂` at the shifted layer.
-/

public import AKS.Uniform.Layered
public import AKS.Uniform.Size
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Uniform

/-! **Largest input** -/

theorem le_maxIn {x : ℕ} : ∀ {xs : List ℕ}, x ∈ xs → x ≤ maxIn xs
  | _ :: _, List.Mem.head _ => le_max_left _ _
  | _ :: _, List.Mem.tail _ h => (le_maxIn h).trans (le_max_right _ _)

theorem maxIn_le {m : ℕ} : ∀ {xs : List ℕ}, (∀ x ∈ xs, x ≤ m) → maxIn xs ≤ m
  | [], _ => Nat.zero_le _
  | _ :: _, h => max_le (h _ List.mem_cons_self) (maxIn_le fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

theorem size_le_maxIn {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x.size ≤ (maxIn xs).size :=
  Nat.size_le_size (le_maxIn h)

theorem size_maxIn_mono {xs ys : List ℕ} (h : ∀ x ∈ xs, x ∈ ys) :
    (maxIn xs).size ≤ (maxIn ys).size :=
  Nat.size_le_size (maxIn_le fun x hx ↦ le_maxIn (h x hx))

/-! **Argument passing** -/

theorem map_range_ofList (xs : List ℕ) (k : ℕ) (hk : k ≤ xs.length) :
    (List.range k).map (Store.ofList xs) = xs.take k := by
  apply List.ext_getElem (by simp [hk])
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [Store.ofList, List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < xs.length)]

theorem map_range_update (s : Store) (k r v : ℕ) (hr : k ≤ r) :
    (List.range k).map (Function.update s r v) = (List.range k).map s := by
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  exact Function.update_of_ne (by omega) _ _

/-! **The combinator** -/

/-- Partner program of `N₁` then `N₂`, for `k` parameter registers followed by `w, τ`. -/
def appendPartner (k : ℕ) (P₁ P₂ D₁ : Prog) : Prog :=
  .seq (.call D₁ (List.range k) (k + 2))
    (.ite (.lt (.reg (k + 1)) (.reg (k + 2)))
      (.call P₁ (List.range (k + 2)) 0)
      (.seq (.set (k + 1) (.sub (.reg (k + 1)) (.reg (k + 2))))
        (.call P₂ (List.range (k + 2)) 0)))

/-- Depth program of `N₁` then `N₂`. -/
def appendDepth (k : ℕ) (D₁ D₂ : Prog) : Prog :=
  .seq (.call D₁ (List.range k) k)
    (.seq (.call D₂ (List.range k) (k + 1)) (.set 0 (.add (.reg k) (.reg (k + 1)))))

variable {ι : Type*} {wires : ι → ℕ} {N₁ N₂ : (i : ι) → Layered (wires i)} {enc : ι → List ℕ}

/-- `N₁ i` followed by `N₂ i`. -/
def Layered.append {n : ℕ} (L₁ L₂ : Layered n) : Layered n := ⟨L₁.layers ++ L₂.layers⟩

theorem Layered.partner_append_lt {n : ℕ} (L₁ L₂ : Layered n) {τ : ℕ} (h : τ < L₁.layers.length)
    (w : Fin n) : (L₁.append L₂).partner τ w = L₁.partner τ w := by
  simp [Layered.partner, Layered.append, List.getElem?_append_left h]

theorem Layered.partner_append_ge {n : ℕ} (L₁ L₂ : Layered n) {τ : ℕ} (h : L₁.layers.length ≤ τ)
    (w : Fin n) : (L₁.append L₂).partner τ w = L₂.partner (τ - L₁.layers.length) w := by
  simp [Layered.partner, Layered.append, List.getElem?_append_right h]

/-- Argument registers `0, …, m - 1` that agree with `xs` pass `xs.take m`. -/
theorem map_range_eq {s : Store} {xs : List ℕ} {m : ℕ} (hm : m ≤ xs.length)
    (h : ∀ j < m, s j = xs.getD j 0) : (List.range m).map s = xs.take m := by
  apply List.ext_getElem (by simp [hm])
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, h j h1,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < xs.length), Option.getD_some]

theorem appendPartner_eval (k : ℕ) (P₁ P₂ D₁ : Prog) (e : List ℕ) (he : e.length = k) (w τ : ℕ) :
    (appendPartner k P₁ P₂ D₁).eval (e ++ [w, τ]) =
      if τ < D₁.eval e then P₁.eval (e ++ [w, τ]) else P₂.eval (e ++ [w, τ - D₁.eval e]) := by
  subst he
  have hτ : Store.ofList (e ++ [w, τ]) (e.length + 1) = τ := by simp [Store.ofList]
  have hD : (D₁.run (Store.ofList e)).1 0 = D₁.eval e := rfl
  have h1 : (List.range e.length).map (Store.ofList (e ++ [w, τ])) = e := by
    rw [map_range_ofList _ _ (by simp)]; simp
  have h2 : (List.range (e.length + 2)).map
      (Function.update (Store.ofList (e ++ [w, τ])) (e.length + 2) (D₁.eval e)) = e ++ [w, τ] := by
    rw [map_range_update _ _ _ _ le_rfl, map_range_ofList _ _ (by simp)]
    simp
  have h3 : (List.range (e.length + 2)).map
      (Function.update (Function.update (Store.ofList (e ++ [w, τ])) (e.length + 2) (D₁.eval e))
        (e.length + 1) (τ - D₁.eval e)) = e ++ [w, τ - D₁.eval e] := by
    rw [map_range_eq (xs := e ++ [w, τ - D₁.eval e]) (by simp)]
    · simp
    · intro j hj
      rcases (show j < e.length ∨ j = e.length ∨ j = e.length + 1 by omega) with hj | rfl | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        simp [Store.ofList, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        simp [Store.ofList]
      · simp
  change ((appendPartner e.length P₁ P₂ D₁).run (Store.ofList (e ++ [w, τ]))).1 0 = _
  simp only [appendPartner, Prog.run_seq, Prog.run_call, Prog.run_ite, Prog.run_set, h1,
    Expr.val, Function.update_of_ne (show e.length + 1 ≠ e.length + 2 by omega), hτ,
    Function.update_self, hD]
  by_cases hlt : τ < D₁.eval e
  · simp only [hlt, ite_true, ne_eq, one_ne_zero, not_false_eq_true, h2, Function.update_self]
    rfl
  · simp only [hlt, ite_false, ne_eq, not_true_eq_false, Function.update_self, h3]
    rfl

theorem appendDepth_eval (k : ℕ) (D₁ D₂ : Prog) (e : List ℕ) (he : e.length = k) :
    (appendDepth k D₁ D₂).eval e = D₁.eval e + D₂.eval e := by
  subst he
  have h1 : (List.range e.length).map (Store.ofList e) = e := by
    rw [map_range_ofList _ _ le_rfl]; simp
  have h2 : (List.range e.length).map
      (Function.update (Store.ofList e) e.length (D₁.eval e)) = e := by
    rw [map_range_update _ _ _ _ le_rfl, h1]
  have hD : (D₁.run (Store.ofList e)).1 0 = D₁.eval e := rfl
  change ((appendDepth e.length D₁ D₂).run (Store.ofList e)).1 0 = _
  simp only [appendDepth, Prog.run_seq, Prog.run_call, Prog.run_set, h1, hD, h2,
    Expr.val, Function.update_self, Function.update_of_ne (show e.length ≠ e.length + 1 by omega)]
  rfl

theorem appendPartner_cost_le (k : ℕ) (P₁ P₂ D₁ : Prog) (e : List ℕ) (he : e.length = k)
    (w τ : ℕ) :
    (appendPartner k P₁ P₂ D₁).cost (e ++ [w, τ]) ≤
      D₁.cost e + (if τ < D₁.eval e then P₁.cost (e ++ [w, τ]) else P₂.cost (e ++ [w, τ - D₁.eval e])) +
        2 * (τ.size + (D₁.eval e).size) + 2 * k + 12 := by
  subst he
  have hτ : Store.ofList (e ++ [w, τ]) (e.length + 1) = τ := by simp [Store.ofList]
  have hD : (D₁.run (Store.ofList e)).1 0 = D₁.eval e := rfl
  have hDc : (D₁.run (Store.ofList e)).2 = D₁.cost e := rfl
  have h1 : (List.range e.length).map (Store.ofList (e ++ [w, τ])) = e := by
    rw [map_range_ofList _ _ (by simp)]; simp
  have h2 : (List.range (e.length + 2)).map
      (Function.update (Store.ofList (e ++ [w, τ])) (e.length + 2) (D₁.eval e)) = e ++ [w, τ] := by
    rw [map_range_update _ _ _ _ le_rfl, map_range_ofList _ _ (by simp)]
    simp
  have h3 : (List.range (e.length + 2)).map
      (Function.update (Function.update (Store.ofList (e ++ [w, τ])) (e.length + 2) (D₁.eval e))
        (e.length + 1) (τ - D₁.eval e)) = e ++ [w, τ - D₁.eval e] := by
    rw [map_range_eq (xs := e ++ [w, τ - D₁.eval e]) (by simp)]
    · simp
    · intro j hj
      rcases (show j < e.length ∨ j = e.length ∨ j = e.length + 1 by omega) with hj | rfl | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        simp [Store.ofList, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        simp [Store.ofList]
      · simp
  have hsub : (τ - D₁.eval e).size ≤ τ.size := Nat.size_le_size (Nat.sub_le _ _)
  change ((appendPartner e.length P₁ P₂ D₁).run (Store.ofList (e ++ [w, τ]))).2 ≤ _
  simp only [appendPartner, Prog.run_seq, Prog.run_call, Prog.run_ite, Prog.run_set, h1,
    Expr.val, Expr.cost, Expr.linCost, Function.update_of_ne (show e.length + 1 ≠ e.length + 2 by omega),
    hτ, Function.update_self, hD, hDc, List.length_range]
  by_cases hlt : τ < D₁.eval e
  · simp only [hlt, ite_true, ne_eq, one_ne_zero, not_false_eq_true, h2]
    have : (P₁.run (Store.ofList (e ++ [w, τ]))).2 = P₁.cost (e ++ [w, τ]) := rfl
    omega
  · simp only [hlt, ite_false, ne_eq, not_true_eq_false, h3]
    have : (P₂.run (Store.ofList (e ++ [w, τ - D₁.eval e]))).2 = P₂.cost (e ++ [w, τ - D₁.eval e]) := rfl
    omega

theorem appendDepth_cost_le (k : ℕ) (D₁ D₂ : Prog) (e : List ℕ) (he : e.length = k) :
    (appendDepth k D₁ D₂).cost e ≤
      D₁.cost e + D₂.cost e + (D₁.eval e).size + (D₂.eval e).size + 2 * k + 8 := by
  subst he
  have h1 : (List.range e.length).map (Store.ofList e) = e := by
    rw [map_range_ofList _ _ le_rfl]; simp
  have h2 : (List.range e.length).map
      (Function.update (Store.ofList e) e.length (D₁.eval e)) = e := by
    rw [map_range_update _ _ _ _ le_rfl, h1]
  have hD : (D₁.run (Store.ofList e)).1 0 = D₁.eval e := rfl
  have hDc : (D₁.run (Store.ofList e)).2 = D₁.cost e := rfl
  have hE : (D₂.run (Store.ofList e)).1 0 = D₂.eval e := rfl
  have hEc : (D₂.run (Store.ofList e)).2 = D₂.cost e := rfl
  change ((appendDepth e.length D₁ D₂).run (Store.ofList e)).2 ≤ _
  simp only [appendDepth, Prog.run_seq, Prog.run_call, Prog.run_set, h1, hD, hDc, h2, hE, hEc,
    Expr.val, Expr.cost, Expr.linCost, Function.update_self,
    Function.update_of_ne (show e.length ≠ e.length + 1 by omega), List.length_range]
  omega

/-! **Assembly** -/

theorem pow_mono {a b d₁ d : ℕ} (hab : a ≤ b) (hd : d₁ ≤ d) : (a + 1) ^ d₁ ≤ (b + 1) ^ d :=
  (Nat.pow_le_pow_left (by omega) d₁).trans (Nat.pow_le_pow_right (by omega) hd)

theorem mem_inputs_of_mem_enc {x n w τ : ℕ} {e : List ℕ} (h : x ∈ e) : x ∈ n :: e ++ [w, τ] := by
  simp [h]

theorem maxIn_shift_le (n w τ t : ℕ) (e : List ℕ) (ht : t ≤ τ) :
    maxIn (n :: e ++ [w, t]) ≤ maxIn (n :: e ++ [w, τ]) := by
  apply maxIn_le
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact le_maxIn (by simp)
  rcases List.mem_append.mp hx with hx | hx
  · exact le_maxIn (mem_inputs_of_mem_enc hx)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact le_maxIn (by simp)
    · exact ht.trans (le_maxIn (by simp))

/-- `N₁ i` then `N₂ i` is a uniform family when both are, with parameters of fixed length `k`. -/
def Family.append (F₁ : Family wires N₁ enc) (F₂ : Family wires N₂ enc) (k : ℕ)
    (hk : ∀ i, (enc i).length = k) : Family wires (fun i ↦ (N₁ i).append (N₂ i)) enc where
  partnerProg := appendPartner k F₁.partnerProg F₂.partnerProg F₁.depthProg
  depthProg := appendDepth k F₁.depthProg F₂.depthProg
  c := 4 * F₁.c + 2 * F₂.c + 2 * k + 16
  d := max (max F₁.d F₂.d) 1
  partner_eval i w τ := by
    rw [appendPartner_eval _ _ _ _ _ (hk i), F₁.depth_eval]
    split
    · rename_i h; rw [F₁.partner_eval, Layered.partner_append_lt _ _ h]
    · rename_i h; rw [F₂.partner_eval, Layered.partner_append_ge _ _ (by omega)]
  depth_eval i := by
    rw [appendDepth_eval _ _ _ _ (hk i), F₁.depth_eval, F₂.depth_eval]
    simp [Layered.append]
  partner_cost i w τ hτ := by
    set b := (maxIn (wires i :: enc i ++ [w.val, τ])).size
    set D := max (max F₁.d F₂.d) 1
    set L₁ := (N₁ i).layers.length
    have hX1 : 1 ≤ (b + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    have hXb : b + 1 ≤ (b + 1) ^ D := Nat.le_self_pow (by omega) _
    have hk1 : k ≤ k * (b + 1) ^ D := Nat.le_mul_of_pos_right k hX1
    have hbE : (maxIn (wires i :: enc i)).size ≤ b :=
      size_maxIn_mono fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact mem_inputs_of_mem_enc hx
    have hD1 : F₁.depthProg.cost (enc i) ≤ F₁.c * (b + 1) ^ D :=
      (F₁.depth_cost i).trans (Nat.mul_le_mul_left _ (pow_mono hbE (by omega)))
    have hsz : (F₁.depthProg.eval (enc i)).size ≤ b + F₁.depthProg.cost (enc i) :=
      Prog.size_eval_le _ _ b fun x hx ↦ size_le_maxIn (mem_inputs_of_mem_enc hx)
    have hτs : τ.size ≤ b := size_le_maxIn (by simp)
    have hbr : (if τ < F₁.depthProg.eval (enc i) then F₁.partnerProg.cost (enc i ++ [w.val, τ])
        else F₂.partnerProg.cost (enc i ++ [w.val, τ - F₁.depthProg.eval (enc i)])) ≤
        F₁.c * (b + 1) ^ D + F₂.c * (b + 1) ^ D := by
      rw [F₁.depth_eval]
      split
      · rename_i h
        exact ((F₁.partner_cost i w τ h).trans
          (Nat.mul_le_mul_left _ (pow_mono le_rfl (by omega)))).trans (Nat.le_add_right _ _)
      · rename_i h
        have hτ' : τ - L₁ < (N₂ i).layers.length := by
          simp only [Layered.append, List.length_append] at hτ; omega
        exact ((F₂.partner_cost i w (τ - L₁) hτ').trans (Nat.mul_le_mul_left _
          (pow_mono (Nat.size_le_size (maxIn_shift_le _ _ _ _ _ (Nat.sub_le _ _))) (by omega)))).trans
          (Nat.le_add_left _ _)
    have hc := appendPartner_cost_le k F₁.partnerProg F₂.partnerProg F₁.depthProg (enc i) (hk i) w τ
    show _ ≤ (4 * F₁.c + 2 * F₂.c + 2 * k + 16) * (b + 1) ^ D
    have e : (4 * F₁.c + 2 * F₂.c + 2 * k + 16) * (b + 1) ^ D =
        4 * (F₁.c * (b + 1) ^ D) + 2 * (F₂.c * (b + 1) ^ D) + 2 * (k * (b + 1) ^ D) + 16 * (b + 1) ^ D := by
      ring
    rw [e]
    generalize F₁.c * (b + 1) ^ D = A at *
    generalize F₂.c * (b + 1) ^ D = B at *
    generalize k * (b + 1) ^ D = K at *
    generalize (b + 1) ^ D = X at *
    omega
  depth_cost i := by
    set b := (maxIn (wires i :: enc i)).size
    set D := max (max F₁.d F₂.d) 1
    have hX1 : 1 ≤ (b + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    have hXb : b + 1 ≤ (b + 1) ^ D := Nat.le_self_pow (by omega) _
    have hk1 : k ≤ k * (b + 1) ^ D := Nat.le_mul_of_pos_right k hX1
    have hD1 : F₁.depthProg.cost (enc i) ≤ F₁.c * (b + 1) ^ D :=
      (F₁.depth_cost i).trans (Nat.mul_le_mul_left _ (pow_mono le_rfl (by omega)))
    have hD2 : F₂.depthProg.cost (enc i) ≤ F₂.c * (b + 1) ^ D :=
      (F₂.depth_cost i).trans (Nat.mul_le_mul_left _ (pow_mono le_rfl (by omega)))
    have hs1 : (F₁.depthProg.eval (enc i)).size ≤ b + F₁.depthProg.cost (enc i) :=
      Prog.size_eval_le _ _ b fun x hx ↦ size_le_maxIn (List.mem_cons_of_mem _ hx)
    have hs2 : (F₂.depthProg.eval (enc i)).size ≤ b + F₂.depthProg.cost (enc i) :=
      Prog.size_eval_le _ _ b fun x hx ↦ size_le_maxIn (List.mem_cons_of_mem _ hx)
    have hc := appendDepth_cost_le k F₁.depthProg F₂.depthProg (enc i) (hk i)
    show _ ≤ (4 * F₁.c + 2 * F₂.c + 2 * k + 16) * (b + 1) ^ D
    have e : (4 * F₁.c + 2 * F₂.c + 2 * k + 16) * (b + 1) ^ D =
        4 * (F₁.c * (b + 1) ^ D) + 2 * (F₂.c * (b + 1) ^ D) + 2 * (k * (b + 1) ^ D) + 16 * (b + 1) ^ D := by
      ring
    rw [e]
    generalize F₁.c * (b + 1) ^ D = A at *
    generalize F₂.c * (b + 1) ^ D = B at *
    generalize k * (b + 1) ^ D = K at *
    generalize (b + 1) ^ D = X at *
    omega

end Uniform

end
