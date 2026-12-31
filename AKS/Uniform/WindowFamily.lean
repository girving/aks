module
/-
  # Windowed Families

  `Family.window`: if `N i` on `wires i` wires is a uniform family, so is `N i` cut down to the
  window `[lo i, lo i + n i)`, given programs for `lo i` and `n i` and `wires i` at most one bit
  longer than `n i` and the parameters. The partner program asks `N i` about wire `lo i + w` and
  keeps a partner `p` only if it is in the window, as `p - lo i`.
-/

public import AKS.Uniform.Window
public import AKS.Uniform.RestrictFamily

@[expose] public section

namespace Uniform

/-- The arguments `e ++ [lo + w, τ]` for the big network's partner program. -/
def windowArgs (k : ℕ) : List Expr :=
  regs (List.range k) ++ [.add (.reg (k + 2)) (.reg k), .reg (k + 1)]

/-- The big network's partner of `lo + w`, shifted down by `lo`, if it is in the window. -/
def windowPartner (k : ℕ) (P loP nP : Prog) : Prog :=
  .seq (.call loP (regs (List.range k)) (k + 2))
  (.seq (.call nP (regs (List.range k)) (k + 3))
  (.seq (.call P (windowArgs k) (k + 4))
  (.ite (.lt (.reg (k + 2)) (.reg (k + 4)))
    (.ite (.lt (.sub (.sub (.reg (k + 4)) (.lit 1)) (.reg (k + 2))) (.reg (k + 3)))
      (.set 0 (.sub (.reg (k + 4)) (.reg (k + 2))))
      (.set 0 (.lit 0)))
    (.set 0 (.lit 0)))))

theorem windowArgs_cost (k : ℕ) (s : Store) :
    ((windowArgs k).map (·.cost s)).sum = k + Expr.linCost (s (k + 2)) (s k) + 3 := by
  simp only [windowArgs, List.map_append, List.sum_append, regs_cost, List.length_range,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Expr.val]
  omega

theorem windowPartner_args (k : ℕ) (e : List ℕ) (he : e.length = k) (w τ lo n : ℕ) :
    (List.range k).map (Store.ofList (e ++ [w, τ])) = e ∧
    (List.range k).map (Function.update (Store.ofList (e ++ [w, τ])) (k + 2) lo) = e ∧
    (windowArgs k).map
      (·.val (Function.update (Function.update (Store.ofList (e ++ [w, τ])) (k + 2) lo) (k + 3) n)) =
      e ++ [lo + w, τ] := by
  subst he
  refine ⟨?_, ?_, ?_⟩
  · rw [map_range_ofList _ _ (by simp)]; simp
  · rw [map_range_update _ _ _ _ (by omega), map_range_ofList _ _ (by simp)]; simp
  · rw [windowArgs, List.map_append, regs_val, map_range_update _ _ _ _ (by omega),
      map_range_update _ _ _ _ (by omega), map_range_ofList _ _ (by simp)]
    simp [Expr.val, Store.ofList]

theorem windowPartner_eval (k : ℕ) (P loP nP : Prog) (e : List ℕ) (he : e.length = k) (w τ : ℕ) :
    (windowPartner k P loP nP).eval (e ++ [w, τ]) =
      if loP.eval e < P.eval (e ++ [loP.eval e + w, τ]) ∧
          P.eval (e ++ [loP.eval e + w, τ]) - 1 - loP.eval e < nP.eval e then
        P.eval (e ++ [loP.eval e + w, τ]) - loP.eval e
      else 0 := by
  obtain ⟨h1, h2, h3⟩ := windowPartner_args k e he w τ (loP.eval e) (nP.eval e)
  change ((windowPartner k P loP nP).run (Store.ofList (e ++ [w, τ]))).1 0 = _
  simp only [windowPartner, Prog.run_seq, Prog.run_call', regs_val, h1, h2, h3, Prog.run_ite,
    Expr.val, Function.update_self, Function.update_of_ne (show k + 2 ≠ k + 4 by omega),
    Function.update_of_ne (show k + 3 ≠ k + 4 by omega)]
  split_ifs <;> simp_all [Expr.val]

theorem windowPartner_cost_le (k : ℕ) (P loP nP : Prog) (e : List ℕ) (he : e.length = k)
    (w τ : ℕ) :
    (windowPartner k P loP nP).cost (e ++ [w, τ]) ≤
      P.cost (e ++ [loP.eval e + w, τ]) + loP.cost e + nP.cost e + 3 * k +
        4 * (loP.eval e).size + 5 * (P.eval (e ++ [loP.eval e + w, τ])).size + (nP.eval e).size +
        w.size + 40 := by
  obtain ⟨h1, h2, h3⟩ := windowPartner_args k e he w τ (loP.eval e) (nP.eval e)
  have hs1 := Nat.size_le_size (Nat.sub_le (P.eval (e ++ [loP.eval e + w, τ])) 1)
  have hs2 := Nat.size_le_size (Nat.sub_le (P.eval (e ++ [loP.eval e + w, τ]) - 1) (loP.eval e))
  have hs3 := Nat.size_le_size (Nat.sub_le (P.eval (e ++ [loP.eval e + w, τ])) (loP.eval e))
  have hs4 := Nat.size_le_size (Nat.sub_le (P.eval (e ++ [loP.eval e + w, τ])) (1 + loP.eval e))
  change ((windowPartner k P loP nP).run (Store.ofList (e ++ [w, τ]))).2 ≤ _
  simp only [windowPartner, Prog.run_seq, Prog.run_call', regs_val, regs_cost, h1, h2, h3,
    windowArgs_cost, List.length_range, Prog.run_ite, Expr.val, Function.update_self,
    Function.update_of_ne (show k + 2 ≠ k + 3 by omega),
    Function.update_of_ne (show k + 2 ≠ k + 4 by omega),
    Function.update_of_ne (show k + 3 ≠ k + 4 by omega)]
  have hw : Store.ofList (e ++ [w, τ]) k = w := by subst he; simp [Store.ofList]
  split_ifs <;> simp [Expr.cost, Expr.linCost, Expr.val, hw] <;> omega

variable {ι : Type*} {wires : ι → ℕ} {N : (i : ι) → Layered (wires i)} {enc : ι → List ℕ}

/-- A uniform family cut down to the windows `[lo i, lo i + n i)` of its wires is a uniform
    family. `loP` and `nP` compute `lo i` and `n i` from the parameters, and `wires i` is at most
    one bit longer than the inputs `n i :: enc i`. -/
def Family.window (F : Family wires N enc) (lo n : ι → ℕ) (hn : ∀ i, lo i + n i ≤ wires i)
    (hw : ∀ i, (wires i).size ≤ (maxIn (n i :: enc i)).size + 1) (k : ℕ)
    (hk : ∀ i, (enc i).length = k)
    (loP : Prog) (loP_eval : ∀ i, loP.eval (enc i) = lo i) (cl dl : ℕ)
    (loP_cost : ∀ i, loP.cost (enc i) ≤ cl * ((maxIn (n i :: enc i)).size + 1) ^ dl)
    (nP : Prog) (nP_eval : ∀ i, nP.eval (enc i) = n i) (cn dn : ℕ)
    (nP_cost : ∀ i, nP.cost (enc i) ≤ cn * ((maxIn (n i :: enc i)).size + 1) ^ dn) :
    Family n (fun i ↦ (N i).window (lo i) (n i) (hn i)) enc where
  partnerProg := windowPartner k F.partnerProg loP nP
  depthProg := F.depthProg
  c := 2 ^ F.d * F.c + cl + cn + 3 * k + 51
  d := max (max F.d (max dl dn)) 1
  partner_eval i w τ := by
    have hF : F.partnerProg.eval (enc i ++ [lo i + w.val, τ]) =
        encodeWire ((N i).partner τ (windowWire (lo i) (hn i) w)) :=
      F.partner_eval i (windowWire (lo i) (hn i) w) τ
    rw [windowPartner_eval _ _ _ _ _ (hk i), loP_eval, nP_eval, hF, Layered.partner_window]
    cases (N i).partner τ (windowWire (lo i) (hn i) w) with
    | none => simp [encodeWire]
    | some p =>
      rw [Option.bind_some, inWindow]
      by_cases hc : lo i ≤ p.val ∧ p.val < lo i + n i
      · rw [dite_eq_left_of_eq_true (eq_true hc)]
        have hc2 : lo i < p.val + 1 ∧ p.val + 1 - 1 - lo i < n i := ⟨by omega, by omega⟩
        simp only [encodeWire]
        exact (ite_eq_left_of_eq_true _ _ (eq_true hc2)).trans (by omega)
      · rw [dite_eq_right_of_eq_false (eq_false hc)]
        have hc2 : ¬(lo i < p.val + 1 ∧ p.val + 1 - 1 - lo i < n i) := by omega
        simp only [encodeWire]
        exact ite_eq_right_of_eq_false _ _ (eq_false hc2)
  depth_eval i := by rw [F.depth_eval, Layered.length_window]
  partner_cost i w τ := by
    set B := (maxIn (n i :: enc i ++ [w.val, τ])).size
    set D := max (max F.d (max dl dn)) 1
    have hX1 : 1 ≤ (B + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    have hXB : B + 1 ≤ (B + 1) ^ D := Nat.le_self_pow (by omega) _
    have hk1 : k ≤ k * (B + 1) ^ D := Nat.le_mul_of_pos_right k hX1
    have hpow : ∀ {e}, e ≤ D → (B + 1) ^ e ≤ (B + 1) ^ D := fun h ↦ Nat.pow_le_pow_right (by omega) h
    have hn' : (maxIn (n i :: enc i)).size ≤ B :=
      size_maxIn_mono fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact mem_inputs_of_mem_enc hx
    have hwB : (wires i).size ≤ B + 1 := (hw i).trans (by omega)
    have hlo : lo i + w.val ≤ wires i := by have := hn i; omega
    have hF : F.partnerProg.cost (enc i ++ [lo i + w.val, τ]) ≤ 2 ^ F.d * F.c * (B + 1) ^ D := by
      have h : F.partnerProg.cost (enc i ++ [lo i + w.val, τ]) ≤
          F.c * ((maxIn (wires i :: enc i ++ [lo i + w.val, τ])).size + 1) ^ F.d :=
        F.partner_cost i (windowWire (lo i) (hn i) w) τ
      have hs : (maxIn (wires i :: enc i ++ [lo i + w.val, τ])).size ≤ B + 1 := by
        apply size_maxIn_le
        intro x hx
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | hx | rfl | rfl
        · exact hwB
        · have : x.size ≤ B := size_le_maxIn (mem_inputs_of_mem_enc hx)
          omega
        · exact (Nat.size_le_size hlo).trans hwB
        · have : x.size ≤ B := size_le_maxIn (by simp)
          omega
      refine h.trans (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show _ ≤ B + 2 by
        omega) _)) ?_)
      exact (two_pow_bound _ _ _).trans (Nat.mul_le_mul_left _ (hpow (by omega)))
    have hL : loP.cost (enc i) ≤ cl * (B + 1) ^ D :=
      (loP_cost i).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans (hpow (by omega))))
    have hN : nP.cost (enc i) ≤ cn * (B + 1) ^ D :=
      (nP_cost i).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans (hpow (by omega))))
    have hx : (F.partnerProg.eval (enc i ++ [lo i + w.val, τ])).size ≤ B + 1 := by
      have h : F.partnerProg.eval (enc i ++ [lo i + w.val, τ]) =
          encodeWire ((N i).partner τ (windowWire (lo i) (hn i) w)) :=
        F.partner_eval i (windowWire (lo i) (hn i) w) τ
      rw [h]
      exact (Nat.size_le_size (encodeWire_le _)).trans hwB
    have hlos : (lo i).size ≤ B + 1 := (Nat.size_le_size (by have := hn i; omega)).trans hwB
    have hns : (nP.eval (enc i)).size ≤ B := by rw [nP_eval]; exact size_le_maxIn (by simp)
    have hws : w.val.size ≤ B := size_le_maxIn (by simp)
    have hc := windowPartner_cost_le k F.partnerProg loP nP (enc i) (hk i) w.val τ
    rw [loP_eval] at hc
    show _ ≤ (2 ^ F.d * F.c + cl + cn + 3 * k + 51) * (B + 1) ^ D
    have e : (2 ^ F.d * F.c + cl + cn + 3 * k + 51) * (B + 1) ^ D =
        2 ^ F.d * F.c * (B + 1) ^ D + cl * (B + 1) ^ D + cn * (B + 1) ^ D + 3 * (k * (B + 1) ^ D) +
          51 * (B + 1) ^ D := by
      ring
    rw [e]
    omega
  depth_cost i := by
    set B := (maxIn (n i :: enc i)).size
    set D := max (max F.d (max dl dn)) 1
    have h := F.depth_cost i
    have hs := size_maxIn_swap (e := enc i) (rest := enc i) (fun x hx ↦ hx) (hw i)
    refine h.trans (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show _ ≤ B + 2 by omega) _)) ?_)
    refine (two_pow_bound _ _ _).trans ?_
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega : F.d ≤ D))) ?_
    exact Nat.mul_le_mul_right _ (by omega)

end Uniform

end
