module
/-
  # Cut-Down Families

  `Family.restrict`: if `N i` on `wires i` wires is a uniform family, so is `N i` cut down to
  `n i ≤ wires i` wires, given a program for `n i` and `wires i` at most one bit longer than
  `n i`. The partner program asks `N i` and drops a partner at or above `n i`.
-/

public import AKS.Uniform.Restrict
public import AKS.Uniform.UnionFamily

@[expose] public section

namespace Uniform

/-- The big network's partner if it is below `n`, else none. -/
def restrictPartner (k : ℕ) (P nP : Prog) : Prog :=
  .seq (.call P (regs (List.range (k + 2))) (k + 2))
  (.seq (.call nP (regs (List.range k)) (k + 3))
  (.ite (.lt (.sub (.reg (k + 2)) (.lit 1)) (.reg (k + 3)))
    (.set 0 (.reg (k + 2)))
    (.set 0 (.lit 0))))

theorem restrictPartner_args (k : ℕ) (e : List ℕ) (he : e.length = k) (w τ x : ℕ) :
    (List.range (k + 2)).map (Store.ofList (e ++ [w, τ])) = e ++ [w, τ] ∧
    (List.range k).map (Function.update (Store.ofList (e ++ [w, τ])) (k + 2) x) = e := by
  subst he
  constructor
  · rw [map_range_ofList _ _ (by simp)]; simp
  · rw [map_range_update _ _ _ _ (by omega), map_range_ofList _ _ (by simp)]; simp

theorem restrictPartner_eval (k : ℕ) (P nP : Prog) (e : List ℕ) (he : e.length = k) (w τ : ℕ) :
    (restrictPartner k P nP).eval (e ++ [w, τ]) =
      if P.eval (e ++ [w, τ]) - 1 < nP.eval e then P.eval (e ++ [w, τ]) else 0 := by
  obtain ⟨h1, h2⟩ := restrictPartner_args k e he w τ (P.eval (e ++ [w, τ]))
  change ((restrictPartner k P nP).run (Store.ofList (e ++ [w, τ]))).1 0 = _
  simp only [restrictPartner, Prog.run_seq, Prog.run_call', regs_val, h1, h2, Prog.run_ite,
    Expr.val, Function.update_self, Function.update_of_ne (show k + 2 ≠ k + 3 by omega)]
  split <;> simp_all [Expr.val]

theorem restrictPartner_cost_le (k : ℕ) (P nP : Prog) (e : List ℕ) (he : e.length = k) (w τ : ℕ) :
    (restrictPartner k P nP).cost (e ++ [w, τ]) ≤
      P.cost (e ++ [w, τ]) + nP.cost e + 2 * (P.eval (e ++ [w, τ])).size + (nP.eval e).size +
        2 * k + 14 := by
  obtain ⟨h1, h2⟩ := restrictPartner_args k e he w τ (P.eval (e ++ [w, τ]))
  have hs : (P.eval (e ++ [w, τ]) - 1).size ≤ (P.eval (e ++ [w, τ])).size :=
    Nat.size_le_size (Nat.sub_le _ _)
  change ((restrictPartner k P nP).run (Store.ofList (e ++ [w, τ]))).2 ≤ _
  simp only [restrictPartner, Prog.run_seq, Prog.run_call', regs_val, regs_cost, h1, h2,
    List.length_range, Prog.run_ite, Expr.val, Expr.cost, Expr.linCost, Function.update_self,
    Function.update_of_ne (show k + 2 ≠ k + 3 by omega)]
  split <;> simp [Expr.cost] <;> omega

/-- Sizes over `N :: rest` are at most one more than over `n :: rest` when `N` is at most one
    bit longer than the inputs `n :: e`, all of which `rest` contains. -/
theorem size_maxIn_swap {N n : ℕ} {e rest : List ℕ} (he : ∀ x ∈ e, x ∈ rest)
    (hw : N.size ≤ (maxIn (n :: e)).size + 1) :
    (maxIn (N :: rest)).size ≤ (maxIn (n :: rest)).size + 1 := by
  have h : (maxIn (n :: e)).size ≤ (maxIn (n :: rest)).size :=
    size_maxIn_mono fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (he x hx)
  apply size_maxIn_le
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · have : x.size ≤ (maxIn (n :: rest)).size := size_le_maxIn (List.mem_cons_of_mem _ hx)
    omega

theorem two_pow_bound (c b d : ℕ) : c * (b + 2) ^ d ≤ 2 ^ d * c * (b + 1) ^ d := by
  calc c * (b + 2) ^ d ≤ c * (2 * (b + 1)) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2 ^ d * c * (b + 1) ^ d := by rw [mul_pow]; ring

variable {ι : Type*} {wires : ι → ℕ} {N : (i : ι) → Layered (wires i)} {enc : ι → List ℕ}

/-- A uniform family cut down to `n i ≤ wires i` wires is a uniform family. `nP` computes `n i`
    from the parameters, and `wires i` is at most one bit longer than the inputs `n i :: enc i`. -/
def Family.restrict (F : Family wires N enc) (n : ι → ℕ) (hn : ∀ i, n i ≤ wires i)
    (hw : ∀ i, (wires i).size ≤ (maxIn (n i :: enc i)).size + 1) (k : ℕ) (hk : ∀ i, (enc i).length = k)
    (nP : Prog) (nP_eval : ∀ i, nP.eval (enc i) = n i) (cn dn : ℕ)
    (nP_cost : ∀ i, nP.cost (enc i) ≤ cn * ((maxIn (n i :: enc i)).size + 1) ^ dn) :
    Family n (fun i ↦ (N i).restrict (n i) (hn i)) enc where
  partnerProg := restrictPartner k F.partnerProg nP
  depthProg := F.depthProg
  c := 2 ^ F.d * F.c + cn + 2 * k + 16
  d := max (max F.d dn) 1
  partner_eval i w τ := by
    have hF := F.partner_eval i (Fin.castLE (hn i) w) τ
    simp only [Fin.val_castLE] at hF
    rw [restrictPartner_eval _ _ _ _ (hk i), nP_eval, hF, Layered.partner_restrict]
    cases (N i).partner τ (Fin.castLE (hn i) w) with
    | none => simp [encodeWire]
    | some p =>
      simp only [encodeWire, Nat.add_sub_cancel, Option.bind_some, belowPartner]
      split <;> simp_all [encodeWire]
  depth_eval i := by rw [F.depth_eval]; simp [Layered.restrict]
  partner_cost i w τ := by
    set B := (maxIn (n i :: enc i ++ [w.val, τ])).size
    set D := max (max F.d dn) 1
    have hX1 : 1 ≤ (B + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    have hXB : B + 1 ≤ (B + 1) ^ D := Nat.le_self_pow (by omega) _
    have hk1 : k ≤ k * (B + 1) ^ D := Nat.le_mul_of_pos_right k hX1
    have hpow : ∀ {e}, e ≤ D → (B + 1) ^ e ≤ (B + 1) ^ D := fun h ↦ Nat.pow_le_pow_right (by omega) h
    have hF : F.partnerProg.cost (enc i ++ [w.val, τ]) ≤ 2 ^ F.d * F.c * (B + 1) ^ D := by
      have h := F.partner_cost i (Fin.castLE (hn i) w) τ
      simp only [Fin.val_castLE] at h
      have hs : (maxIn (wires i :: enc i ++ [w.val, τ])).size ≤ B + 1 :=
        size_maxIn_swap (e := enc i) (rest := enc i ++ [w.val, τ]) (fun x hx ↦ by simp [hx]) (hw i)
      refine h.trans (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show _ ≤ B + 2 by
        omega) _)) ?_)
      exact (two_pow_bound _ _ _).trans (Nat.mul_le_mul_left _ (hpow (by omega)))
    have hn' : (maxIn (n i :: enc i)).size ≤ B :=
      size_maxIn_mono fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact mem_inputs_of_mem_enc hx
    have hN : nP.cost (enc i) ≤ cn * (B + 1) ^ D :=
      (nP_cost i).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans (hpow (by omega))))
    have hx : (F.partnerProg.eval (enc i ++ [w.val, τ])).size ≤ B + 1 := by
      have h := F.partner_eval i (Fin.castLE (hn i) w) τ
      simp only [Fin.val_castLE] at h
      rw [h]
      have h1 := Nat.size_le_size (encodeWire_le ((N i).partner τ (Fin.castLE (hn i) w)))
      have := hw i
      omega
    have hns : (nP.eval (enc i)).size ≤ B := by rw [nP_eval]; exact size_le_maxIn (by simp)
    have hc := restrictPartner_cost_le k F.partnerProg nP (enc i) (hk i) w.val τ
    show _ ≤ (2 ^ F.d * F.c + cn + 2 * k + 16) * (B + 1) ^ D
    have e : (2 ^ F.d * F.c + cn + 2 * k + 16) * (B + 1) ^ D =
        2 ^ F.d * F.c * (B + 1) ^ D + cn * (B + 1) ^ D + 2 * (k * (B + 1) ^ D) + 16 * (B + 1) ^ D := by
      ring
    rw [e]
    omega
  depth_cost i := by
    set B := (maxIn (n i :: enc i)).size
    set D := max (max F.d dn) 1
    have h := F.depth_cost i
    have hs := size_maxIn_swap (e := enc i) (rest := enc i) (fun x hx ↦ hx) (hw i)
    refine h.trans (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show _ ≤ B + 2 by omega) _)) ?_)
    refine (two_pow_bound _ _ _).trans ?_
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega : F.d ≤ D))) ?_
    exact Nat.mul_le_mul_right _ (by omega)

end Uniform

end
