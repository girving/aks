module
/-
  # The Partner Program of a Union

  `unionPartner` finds a wire's part and position, computes the part's parameters, asks the
  part's family for the partner, and embeds the answer back. `unionPartner_eval` says what it
  computes in terms of its subprograms; `UnionFamily.lean` connects that to `Parts.union`.

  Registers: `0, …, k - 1` hold the union's parameters, `k` the wire, `k + 1` the layer,
  `k + 2` the part plus one, `k + 3` the position, `k + 4, …, k + 3 + k'` the part's parameters,
  `k + 4 + k'` the partner within the part plus one, `k + 5 + k'` its wire in the union.
-/

public import AKS.Uniform.Append

@[expose] public section

namespace Uniform

/-- The union's parameters as call arguments. -/
def argsE (k : ℕ) : List Expr := regs (List.range k)

/-- Write the part's parameters `P (params, part, r)` for `r < m` to registers `k + 4 + r`. -/
def paramsProg (k : ℕ) (P : Prog) : ℕ → Prog
  | 0 => .skip
  | m + 1 => .seq (paramsProg k P m)
      (.call P (argsE k ++ [.sub (.reg (k + 2)) (.lit 1), .lit m]) (k + 4 + m))

/-- Partner of a wire in a union of parts. -/
def unionPartner (k k' : ℕ) (partP posP embP encP F : Prog) : Prog :=
  .seq (.call partP (argsE k ++ [.reg k]) (k + 2))
  (.ite (.reg (k + 2))
    (.seq (.call posP (argsE k ++ [.reg k]) (k + 3))
    (.seq (paramsProg k encP k')
    (.seq (.call F (regs ((List.range k').map (k + 4 + ·)) ++ [.reg (k + 3), .reg (k + 1)]) (k + 4 + k'))
    (.ite (.reg (k + 4 + k'))
      (.seq (.call embP (argsE k ++ [.sub (.reg (k + 2)) (.lit 1), .sub (.reg (k + 4 + k')) (.lit 1)])
          (k + 5 + k'))
        (.set 0 (.add (.reg (k + 5 + k')) (.lit 1))))
      (.set 0 (.lit 0))))))
    (.set 0 (.lit 0)))

theorem argsE_val {k : ℕ} {s : Store} {e : List ℕ} (he : e.length = k)
    (hs : ∀ r < k, s r = e.getD r 0) : (argsE k).map (·.val s) = e := by
  rw [argsE, regs_val, map_range_eq (xs := e) (by omega) hs, List.take_of_length_le (by omega)]

theorem paramsProg_run (k : ℕ) (P : Prog) (s : Store) (e : List ℕ) (he : e.length = k)
    (hs : ∀ r < k, s r = e.getD r 0) : ∀ m,
    (∀ x < k + 4, ((paramsProg k P m).run s).1 x = s x) ∧
    (∀ r < m, ((paramsProg k P m).run s).1 (k + 4 + r) = P.eval (e ++ [s (k + 2) - 1, r]))
  | 0 => ⟨fun _ _ ↦ rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | m + 1 => by
    obtain ⟨ih1, ih2⟩ := paramsProg_run k P s e he hs m
    have hargs : (argsE k ++ [Expr.sub (.reg (k + 2)) (.lit 1), .lit m]).map
        (fun x : Expr ↦ x.val ((paramsProg k P m).run s).1) = e ++ [s (k + 2) - 1, m] := by
      rw [List.map_append, argsE_val he fun r hr ↦ (ih1 r (by omega)).trans (hs r hr)]
      simp [Expr.val, ih1 (k + 2) (by omega)]
    simp only [paramsProg, Prog.run_seq, Prog.run_call', hargs]
    refine ⟨fun x hx ↦ ?_, fun r hr ↦ ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact ih1 x hx
    · rcases (show r < m ∨ r = m by omega) with hr | rfl
      · rw [Function.update_of_ne (by omega)]; exact ih2 r hr
      · rw [Function.update_self]

/-- What the union's partner program computes, in terms of its subprograms. -/
theorem unionPartner_eval (k k' : ℕ) (partP posP embP encP F : Prog) (e : List ℕ)
    (he : e.length = k) (w τ : ℕ) :
    (unionPartner k k' partP posP embP encP F).eval (e ++ [w, τ]) =
      if partP.eval (e ++ [w]) = 0 then 0 else
        if F.eval ((List.range k').map (fun r ↦ encP.eval (e ++ [partP.eval (e ++ [w]) - 1, r])) ++
            [posP.eval (e ++ [w]), τ]) = 0 then 0 else
          embP.eval (e ++ [partP.eval (e ++ [w]) - 1,
            F.eval ((List.range k').map (fun r ↦ encP.eval (e ++ [partP.eval (e ++ [w]) - 1, r])) ++
              [posP.eval (e ++ [w]), τ]) - 1]) + 1 := by
  set s₀ := Store.ofList (e ++ [w, τ])
  have h0 : ∀ r < k, s₀ r = e.getD r 0 := fun r hr ↦ by
    simp [s₀, Store.ofList, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : r < e.length)]
  have hw : s₀ k = w := by simp [s₀, Store.ofList, ← he]
  have hτ : s₀ (k + 1) = τ := by simp [s₀, Store.ofList, ← he]
  have hA : (argsE k ++ [Expr.reg k]).map (fun x : Expr ↦ x.val s₀) = e ++ [w] := by
    rw [List.map_append, argsE_val he h0]; simp [Expr.val, hw]
  generalize ht : partP.eval (e ++ [w]) = t
  change ((unionPartner k k' partP posP embP encP F).run s₀).1 0 = _
  simp only [unionPartner, Prog.run_seq, Prog.run_call', hA, ht, Prog.run_ite, Expr.val,
    Function.update_self]
  by_cases ht0 : t = 0
  · simp [ht0, Expr.val]
  simp only [ne_eq, ht0, not_false_eq_true, ite_true, ite_false]
  set s₁ := Function.update s₀ (k + 2) t
  have h1 : ∀ r < k, s₁ r = e.getD r 0 := fun r hr ↦
    (Function.update_of_ne (by omega) _ _).trans (h0 r hr)
  have hA1 : (argsE k ++ [Expr.reg k]).map (fun x : Expr ↦ x.val s₁) = e ++ [w] := by
    rw [List.map_append, argsE_val he h1]
    simp [Expr.val, s₁, hw]
  generalize ha : posP.eval (e ++ [w]) = a
  simp only [hA1, ha]
  set s₂ := Function.update s₁ (k + 3) a
  have h2 : ∀ r < k, s₂ r = e.getD r 0 := fun r hr ↦
    (Function.update_of_ne (by omega) _ _).trans (h1 r hr)
  obtain ⟨p1, p2⟩ := paramsProg_run k encP s₂ e he h2 k'
  have hT : s₂ (k + 2) = t := by simp [s₂, s₁]
  have hF : (regs ((List.range k').map (k + 4 + ·)) ++ [Expr.reg (k + 3), .reg (k + 1)]).map
      (fun x : Expr ↦ x.val ((paramsProg k encP k').run s₂).1) =
      (List.range k').map (fun r ↦ encP.eval (e ++ [t - 1, r])) ++ [a, τ] := by
    rw [List.map_append, regs_val, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro r hr
      rw [List.mem_range] at hr
      simp only [Function.comp, p2 r hr, hT]
    · simp only [List.map_cons, List.map_nil, Expr.val, p1 (k + 3) (by omega), p1 (k + 1) (by omega)]
      simp [s₂, s₁, hτ]
  generalize hx : F.eval ((List.range k').map (fun r ↦ encP.eval (e ++ [t - 1, r])) ++ [a, τ]) = x
  simp only [hF, hx]
  by_cases hx0 : x = 0
  · simp [hx0, Expr.val]
  simp only [hx0, not_false_eq_true, ite_true, ite_false]
  set s₄ := Function.update ((paramsProg k encP k').run s₂).1 (k + 4 + k') x
  have h4 : ∀ r < k, s₄ r = e.getD r 0 := fun r hr ↦
    ((Function.update_of_ne (by omega) _ _).trans (p1 r (by omega))).trans (h2 r hr)
  have hE : (argsE k ++ [Expr.sub (.reg (k + 2)) (.lit 1), .sub (.reg (k + 4 + k')) (.lit 1)]).map
      (fun x : Expr ↦ x.val s₄) = e ++ [t - 1, x - 1] := by
    rw [List.map_append, argsE_val he h4]
    simp [Expr.val, s₄, Function.update_of_ne (show k + 2 ≠ k + 4 + k' by omega),
      p1 (k + 2) (by omega), hT]
  simp only [hE, Prog.run_set, Expr.val, Function.update_self]

/-! **Cost** -/

theorem argsE_cost (k : ℕ) (s : Store) : ((argsE k).map (·.cost s)).sum = k := by
  rw [argsE, regs_cost, List.length_range]

/-- Cost of one parameter call beyond the call itself: argument costs and the call step. -/
def paramStep (k v r : ℕ) : ℕ := k + v.size + r.size + 7

theorem paramsProg_cost (k : ℕ) (P : Prog) (s : Store) (e : List ℕ) (he : e.length = k)
    (hs : ∀ r < k, s r = e.getD r 0) : ∀ m,
    ((paramsProg k P m).run s).2 = 1 + ((List.range m).map
      (fun r ↦ P.cost (e ++ [s (k + 2) - 1, r]) + paramStep k (s (k + 2)) r)).sum
  | 0 => rfl
  | m + 1 => by
    have ih := paramsProg_cost k P s e he hs m
    obtain ⟨p1, -⟩ := paramsProg_run k P s e he hs m
    have hargs : (argsE k ++ [Expr.sub (.reg (k + 2)) (.lit 1), .lit m]).map
        (fun x : Expr ↦ x.val ((paramsProg k P m).run s).1) = e ++ [s (k + 2) - 1, m] := by
      rw [List.map_append, argsE_val he fun r hr ↦ (p1 r (by omega)).trans (hs r hr)]
      simp [Expr.val, p1 (k + 2) (by omega)]
    have hc : ((argsE k ++ [Expr.sub (.reg (k + 2)) (.lit 1), .lit m]).map
        (fun x : Expr ↦ x.cost ((paramsProg k P m).run s).1)).sum =
        k + ((s (k + 2)).size + 5) + (m.size + 1) := by
      rw [List.map_append, List.sum_append, argsE_cost]
      simp [Expr.cost, Expr.val, Expr.linCost, p1 (k + 2) (by omega)]
      omega
    simp only [paramsProg, Prog.run_seq, Prog.run_call', hargs]
    rw [hc, ih, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, paramStep]
    omega

/-- The union's partner program costs its subprograms' costs plus a linear overhead in the bit
    lengths of the part `t`, the inner partner `x` and the answer. A wire in no part (`t = 0`)
    stops after the first call. -/
theorem unionPartner_cost_le (k k' : ℕ) (partP posP embP encP F : Prog) (e : List ℕ)
    (he : e.length = k) (w τ : ℕ) :
    let t := partP.eval (e ++ [w])
    let a := posP.eval (e ++ [w])
    let q := (List.range k').map (fun r ↦ encP.eval (e ++ [t - 1, r]))
    let x := F.eval (q ++ [a, τ])
    (unionPartner k k' partP posP embP encP F).cost (e ++ [w, τ]) ≤
      partP.cost (e ++ [w]) + k + 6 + (if t = 0 then 0 else posP.cost (e ++ [w]) +
        ((List.range k').map (fun r ↦ encP.cost (e ++ [t - 1, r]) + paramStep k t r)).sum +
        F.cost (q ++ [a, τ]) + embP.cost (e ++ [t - 1, x - 1]) +
        (embP.eval (e ++ [t - 1, x - 1])).size + t.size + x.size + 2 * k + k' + 24) := by
  intro t a q x
  set s₀ := Store.ofList (e ++ [w, τ])
  have h0 : ∀ r < k, s₀ r = e.getD r 0 := fun r hr ↦ by
    simp [s₀, Store.ofList, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : r < e.length)]
  have hw : s₀ k = w := by simp [s₀, Store.ofList, ← he]
  have hτ : s₀ (k + 1) = τ := by simp [s₀, Store.ofList, ← he]
  have hA : ∀ s : Store, (∀ r < k, s r = e.getD r 0) → s k = w →
      (argsE k ++ [Expr.reg k]).map (fun x : Expr ↦ x.val s) = e ++ [w] := fun s hs hk ↦ by
    rw [List.map_append, argsE_val he hs]; simp [Expr.val, hk]
  have hAc : ∀ s : Store, ((argsE k ++ [Expr.reg k]).map (fun x : Expr ↦ x.cost s)).sum = k + 1 :=
    fun s ↦ by rw [List.map_append, List.sum_append, argsE_cost]; simp [Expr.cost]
  change ((unionPartner k k' partP posP embP encP F).run s₀).2 ≤ _
  simp only [unionPartner, Prog.run_seq, Prog.run_call', hA s₀ h0 hw, hAc, Prog.run_ite, Expr.val,
    Function.update_self]
  by_cases ht0 : t = 0
  · have : partP.eval (e ++ [w]) = t := rfl
    simp only [this, ht0]
    simp [Expr.cost]
    omega
  have htt : partP.eval (e ++ [w]) = t := rfl
  simp only [htt, ne_eq, ht0, not_false_eq_true, ite_true, ite_false]
  set s₁ := Function.update s₀ (k + 2) t
  have h1 : ∀ r < k, s₁ r = e.getD r 0 := fun r hr ↦
    (Function.update_of_ne (by omega) _ _).trans (h0 r hr)
  have hw1 : s₁ k = w := by simp [s₁, hw]
  simp only [hA s₁ h1 hw1]
  set s₂ := Function.update s₁ (k + 3) a
  have h2 : ∀ r < k, s₂ r = e.getD r 0 := fun r hr ↦
    (Function.update_of_ne (by omega) _ _).trans (h1 r hr)
  obtain ⟨p1, p2⟩ := paramsProg_run k encP s₂ e he h2 k'
  have hT : s₂ (k + 2) = t := by simp [s₂, s₁]
  rw [paramsProg_cost k encP s₂ e he h2 k', hT]
  have hF : (regs ((List.range k').map (k + 4 + ·)) ++ [Expr.reg (k + 3), .reg (k + 1)]).map
      (fun x : Expr ↦ x.val ((paramsProg k encP k').run s₂).1) = q ++ [a, τ] := by
    rw [List.map_append, regs_val, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro r hr
      rw [List.mem_range] at hr
      simp only [Function.comp, p2 r hr, hT]
    · simp only [List.map_cons, List.map_nil, Expr.val, p1 (k + 3) (by omega), p1 (k + 1) (by omega)]
      simp [s₂, s₁, hτ]
  have hFc : ((regs ((List.range k').map (k + 4 + ·)) ++ [Expr.reg (k + 3), .reg (k + 1)]).map
      (fun x : Expr ↦ x.cost ((paramsProg k encP k').run s₂).1)).sum = k' + 2 := by
    rw [List.map_append, List.sum_append, regs_cost]; simp [Expr.cost]
  have hxx : F.eval (q ++ [a, τ]) = x := rfl
  simp only [hF, hFc, hxx]
  by_cases hx0 : x = 0
  · simp only [hx0]
    simp [Expr.cost]
    omega
  simp only [hx0, not_false_eq_true, ite_true]
  set s₄ := Function.update ((paramsProg k encP k').run s₂).1 (k + 4 + k') x
  have h4 : ∀ r < k, s₄ r = e.getD r 0 := fun r hr ↦
    ((Function.update_of_ne (by omega) _ _).trans (p1 r (by omega))).trans (h2 r hr)
  have h4t : s₄ (k + 2) = t := by
    simp [s₄, Function.update_of_ne (show k + 2 ≠ k + 4 + k' by omega), p1 (k + 2) (by omega), hT]
  have h4x : s₄ (k + 4 + k') = x := by simp [s₄]
  have hE : (argsE k ++ [Expr.sub (.reg (k + 2)) (.lit 1), .sub (.reg (k + 4 + k')) (.lit 1)]).map
      (fun x : Expr ↦ x.val s₄) = e ++ [t - 1, x - 1] := by
    rw [List.map_append, argsE_val he h4]
    simp [Expr.val, h4t, h4x]
  have hEc : ((argsE k ++ [Expr.sub (.reg (k + 2)) (.lit 1), .sub (.reg (k + 4 + k')) (.lit 1)]).map
      (fun x : Expr ↦ x.cost s₄)).sum = k + (t.size + 5) + (x.size + 5) := by
    rw [List.map_append, List.sum_append, argsE_cost]
    simp [Expr.cost, Expr.val, Expr.linCost, h4t, h4x]
    omega
  simp only [hE, hEc, Prog.run_set, Expr.cost, Expr.val, Function.update_self, Expr.linCost]
  simp
  omega

end Uniform

end
