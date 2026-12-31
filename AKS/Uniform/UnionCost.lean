module
/-
  # The Cost of a Union

  `UnionSpec.partner_cost_le`: the union's partner program costs at most
  `unionC (b + 1)^unionD`, explicit in the inner family's and the helper programs' constants.
  `UnionSpec.family`: a union of parts, each an instance of a uniform family, is a uniform
  family.
-/

public import AKS.Uniform.UnionFamily

@[expose] public section

namespace Uniform

namespace UnionSpec

variable {ι ι' : Type*} {wires : ι → ℕ} {enc : ι → List ℕ} {wires' : ι' → ℕ} {enc' : ι' → List ℕ}
  {N' : (i' : ι') → Layered (wires' i')} (U : UnionSpec wires enc wires' enc')

theorem partner_cost_le (F : Family wires' N' enc') (i : ι) (w : Fin (wires i)) (τ : ℕ) :
    (unionPartner U.k U.k' U.partP U.posP U.embP U.encP F.partnerProg).cost (enc i ++ [w.val, τ]) ≤
      unionC U.c U.d F.c F.d U.k U.k' *
        ((maxIn (wires i :: enc i ++ [w.val, τ])).size + 1) ^ unionD U.d F.d := by
  set B := (maxIn (wires i :: enc i ++ [w.val, τ])).size
  have hE : ∀ x ∈ enc i, x.size ≤ B := fun x hx ↦ size_le_maxIn (mem_inputs_of_mem_enc hx)
  have hn : (wires i).size ≤ B := size_le_maxIn (by simp)
  have hτB : τ.size ≤ B := size_le_maxIn (by simp)
  have hwB : w.val.size ≤ B := size_le_maxIn (by simp)
  have hltB : ∀ v, v ≤ wires i → v.size ≤ B := fun v hv ↦ (Nat.size_le_size hv).trans hn
  have hH : ∀ P ∈ [U.partP, U.posP, U.encP, U.embP, U.depthP], ∀ xs S, B ≤ S →
      (∀ x ∈ xs, x.size ≤ S) → P.cost (enc i ++ xs) ≤ U.c * (S + 1) ^ U.d := by
    intro P hP xs S hS hxs
    refine (U.cost_le P hP i xs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have : (maxIn (wires i :: enc i ++ xs)).size ≤ S := size_maxIn_le (by
      intro x hx
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · omega
      · exact (hE x hx).trans hS
      · exact hxs x hx)
    omega
  have hsz : ∀ S, B ≤ S → ∀ (P : Prog) (xs : List ℕ), (∀ x ∈ xs, x.size ≤ S) →
      (P.eval (enc i ++ xs)).size ≤ S + P.cost (enc i ++ xs) := by
    intro S hS P xs hxs
    refine Prog.size_eval_le P _ S fun x hx ↦ ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact (hE x hx).trans hS
    · exact hxs x hx
  -- the polynomial scale
  set X := B + 1 with hXdef
  set d₀ := max U.d 1
  have hX1 : 1 ≤ X := by omega
  have h1d₀ : 1 ≤ d₀ := le_max_right _ _
  have hdd₀ : U.d ≤ d₀ := le_max_left _ _
  have hd₀d₀ : d₀ * d₀ ≤ unionD U.d F.d := Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))
  have hd₀ : d₀ ≤ d₀ * d₀ := Nat.le_mul_of_pos_right _ h1d₀
  have hd₀d : d₀ * U.d ≤ d₀ * d₀ := Nat.mul_le_mul_left _ hdd₀
  have hpow : ∀ {a b}, a ≤ b → X ^ a ≤ X ^ b := fun h ↦ Nat.pow_le_pow_right hX1 h
  set Y := X ^ unionD U.d F.d
  have hXd₀ : X ≤ X ^ d₀ := (pow_one X).symm.le.trans (hpow h1d₀)
  have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ hX1
  have hBY : B ≤ Y := by
    have := hXd₀.trans ((hpow hd₀).trans (hpow hd₀d₀)); omega
  have hcY : U.c * X ^ U.d ≤ U.c * Y :=
    Nat.mul_le_mul_left _ (hpow ((hdd₀.trans hd₀).trans hd₀d₀))
  have hkY : ∀ m, m ≤ m * Y := fun m ↦ Nat.le_mul_of_pos_right _ hY1
  have hP : U.partP.cost (enc i ++ [w.val]) ≤ U.c * X ^ U.d :=
    hH _ (by simp) [w.val] B le_rfl (by simp [hwB])
  have hc := unionPartner_cost_le U.k U.k' U.partP U.posP U.embP U.encP F.partnerProg (enc i)
    (U.hk i) w.val τ
  dsimp only at hc
  rw [U.part_eval] at hc
  cases hl : (U.parts i).locate w with
  | none =>
    simp only [hl, ite_true] at hc
    have hU : U.c + 3 * U.k + 31 ≤ unionC U.c U.d F.c F.d U.k U.k' := by unfold unionC; omega
    refine hc.trans (le_trans ?_ (Nat.mul_le_mul_right Y hU))
    have e : (U.c + 3 * U.k + 31) * Y = U.c * Y + 3 * (U.k * Y) + 31 * Y := by ring
    have := hkY U.k
    omega
  | some x =>
    obtain ⟨j, a⟩ := x
    obtain ⟨hj, -⟩ := (U.parts i).emb_locate w j a hl
    have ht : (j + 1).size ≤ B + U.c * X ^ U.d := by
      have h := hsz B le_rfl U.partP [w.val] (by simp [hwB])
      rw [U.part_eval, hl] at h
      exact h.trans (by omega)
    simp only [hl, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, U.pos_eval i w _ hl,
      U.enc_list i hj] at hc
    set T := B + U.c * X ^ U.d with hTdef
    have hjT : j.size ≤ T := (Nat.size_le_size (Nat.le_succ j)).trans ht
    have hTY : T ≤ Y + U.c * Y := by omega
    have hT1 : T + 1 ≤ (U.c + 1) * X ^ d₀ := by
      have : U.c * X ^ U.d ≤ U.c * X ^ d₀ := Nat.mul_le_mul_left _ (hpow hdd₀)
      rw [Nat.add_mul, Nat.one_mul]; omega
    set S₁ := T + U.k'
    have hS1 : S₁ + 1 ≤ (U.c + U.k' + 1) * X ^ d₀ := by
      have h1 : U.k' ≤ U.k' * X ^ d₀ := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hX1)
      have e : (U.c + U.k' + 1) * X ^ d₀ = (U.c + 1) * X ^ d₀ + U.k' * X ^ d₀ := by ring
      omega
    have hEc : ∀ r < U.k', U.encP.cost (enc i ++ [j, r]) ≤ U.c * (S₁ + 1) ^ U.d := fun r hr ↦
      hH _ (by simp) _ S₁ (by omega) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · omega
        · have := size_le_of_lt_pow hr; omega)
    have hCEZ : U.c * (S₁ + 1) ^ U.d ≤ (U.c * (U.c + U.k' + 1) ^ U.d) * X ^ (d₀ * d₀) :=
      calc U.c * (S₁ + 1) ^ U.d ≤ U.c * ((U.c + U.k' + 1) ^ U.d * X ^ (d₀ * U.d)) :=
            Nat.mul_le_mul_left _ (pow_le_of_le_mul hS1)
        _ = (U.c * (U.c + U.k' + 1) ^ U.d) * X ^ (d₀ * U.d) := by ring
        _ ≤ (U.c * (U.c + U.k' + 1) ^ U.d) * X ^ (d₀ * d₀) := Nat.mul_le_mul_left _ (hpow hd₀d)
    have hCE : U.c * (S₁ + 1) ^ U.d ≤ (U.c * (U.c + U.k' + 1) ^ U.d) * Y := hCEZ.trans (Nat.mul_le_mul_left _ (hpow hd₀d₀))
    have hsum : ((List.range U.k').map
        (fun r ↦ U.encP.cost (enc i ++ [j, r]) + paramStep U.k (j + 1) r)).sum ≤ U.k' * (((U.c * (U.c + U.k' + 1) ^ U.d) + U.c + U.k + U.k' + 8) * Y) := by
      have := List.sum_le_length_nsmul ((List.range U.k').map
          (fun r ↦ U.encP.cost (enc i ++ [j, r]) + paramStep U.k (j + 1) r)) (((U.c * (U.c + U.k' + 1) ^ U.d) + U.c + U.k + U.k' + 8) * Y) (by
        intro y hy
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        rw [List.mem_range] at hr
        have h1 := hEc r hr
        have h2 := size_le_of_lt_pow hr
        have e : ((U.c * (U.c + U.k' + 1) ^ U.d) + U.c + U.k + U.k' + 8) * Y = (U.c * (U.c + U.k' + 1) ^ U.d) * Y + U.c * Y + U.k * Y + U.k' * Y + 8 * Y := by ring
        have := hkY U.k
        have := hkY U.k'
        unfold paramStep
        omega)
      simp only [List.length_map, List.length_range, smul_eq_mul] at this
      exact this
    have hQ : ∀ e' ∈ enc' (U.q i j), e'.size ≤ S₁ + (U.c * (U.c + U.k' + 1) ^ U.d) * X ^ (d₀ * d₀) := by
      intro e' he'
      rw [← U.enc_list i hj] at he'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he'
      rw [List.mem_range] at hr
      have h1 := hsz S₁ (by omega) U.encP [j, r] (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · omega
        · have := size_le_of_lt_pow hr; omega)
      have := hEc r hr
      omega
    have hw' : wires' (U.q i j) ≤ wires i := (U.parts i).size_le j
    have hFc : F.partnerProg.cost (enc' (U.q i j) ++ [a.val, τ]) ≤ F.c * (1 + (U.c + U.k' + 1) + (U.c * (U.c + U.k' + 1) ^ U.d)) ^ F.d * Y := by
      have hs : (maxIn (wires' (U.q i j) :: enc' (U.q i j) ++ [a.val, τ])).size ≤
          B + S₁ + (U.c * (U.c + U.k' + 1) ^ U.d) * X ^ (d₀ * d₀) := size_maxIn_le (by
        intro x hx
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | hx | rfl | rfl
        · have := hltB _ hw'; omega
        · have := hQ x hx; omega
        · have := hltB _ (a.isLt.le.trans hw'); omega
        · omega)
      have hm : (maxIn (wires' (U.q i j) :: enc' (U.q i j) ++ [a.val, τ])).size + 1 ≤
          (1 + (U.c + U.k' + 1) + (U.c * (U.c + U.k' + 1) ^ U.d)) * X ^ (d₀ * d₀) := by
        have h1 : X ≤ X ^ (d₀ * d₀) := hXd₀.trans (hpow hd₀)
        have h2 : S₁ ≤ (U.c + U.k' + 1) * X ^ (d₀ * d₀) := by
          have := Nat.mul_le_mul_left (U.c + U.k' + 1) (hpow (a := d₀) hd₀); omega
        have e : (1 + (U.c + U.k' + 1) + (U.c * (U.c + U.k' + 1) ^ U.d)) * X ^ (d₀ * d₀) = X ^ (d₀ * d₀) + (U.c + U.k' + 1) * X ^ (d₀ * d₀) + (U.c * (U.c + U.k' + 1) ^ U.d) * X ^ (d₀ * d₀) := by
          ring
        omega
      calc F.partnerProg.cost (enc' (U.q i j) ++ [a.val, τ])
          ≤ F.c * ((maxIn (wires' (U.q i j) :: enc' (U.q i j) ++ [a.val, τ])).size + 1) ^ F.d :=
            F.partner_cost (U.q i j) a τ
        _ ≤ F.c * ((1 + (U.c + U.k' + 1) + (U.c * (U.c + U.k' + 1) ^ U.d)) ^ F.d * X ^ (d₀ * d₀ * F.d)) := Nat.mul_le_mul_left _ (pow_le_of_le_mul hm)
        _ = F.c * (1 + (U.c + U.k' + 1) + (U.c * (U.c + U.k' + 1) ^ U.d)) ^ F.d * X ^ (d₀ * d₀ * F.d) := by ring
        _ ≤ F.c * (1 + (U.c + U.k' + 1) + (U.c * (U.c + U.k' + 1) ^ U.d)) ^ F.d * Y := Nat.mul_le_mul_left _ (hpow (Nat.mul_le_mul_left _ (le_max_left _ _)))
    have hx : F.partnerProg.eval (enc' (U.q i j) ++ [a.val, τ]) ≤ wires i := by
      rw [F.partner_eval (U.q i j) a τ]; exact (encodeWire_le _).trans hw'
    have hxs := hltB _ hx
    have hx1 := hltB _ ((Nat.sub_le _ 1).trans hx)
    have hembI : ∀ x ∈ [j, F.partnerProg.eval (enc' (U.q i j) ++ [a.val, τ]) - 1], x.size ≤ T := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hjT
      · omega
    have hM := hH U.embP (by simp) _ T (by omega) hembI
    have hCM : U.c * (T + 1) ^ U.d ≤ (U.c * (U.c + 1) ^ U.d) * Y :=
      calc U.c * (T + 1) ^ U.d ≤ U.c * ((U.c + 1) ^ U.d * X ^ (d₀ * U.d)) :=
            Nat.mul_le_mul_left _ (pow_le_of_le_mul hT1)
        _ = (U.c * (U.c + 1) ^ U.d) * X ^ (d₀ * U.d) := by ring
        _ ≤ (U.c * (U.c + 1) ^ U.d) * Y := Nat.mul_le_mul_left _ (hpow (hd₀d.trans hd₀d₀))
    have hy := hsz T (by omega) U.embP _ hembI
    have hpos : U.posP.cost (enc i ++ [w.val]) ≤ U.c * X ^ U.d :=
      hH _ (by simp) [w.val] B le_rfl (by simp [hwB])
    have e : unionC U.c U.d F.c F.d U.k U.k' * Y = 2 * (U.c * Y) + U.k' * (((U.c * (U.c + U.k' + 1) ^ U.d) + U.c + U.k + U.k' + 8) * Y) +
        F.c * (1 + (U.c + U.k' + 1) + (U.c * (U.c + U.k' + 1) ^ U.d)) ^ F.d * Y + 2 * ((U.c * (U.c + 1) ^ U.d) * Y) + 2 * (U.c * Y) + 2 * Y + 3 * (U.k * Y) + U.k' * Y +
        31 * Y := by
      unfold unionC; ring
    rw [e]
    refine hc.trans ?_
    have := hkY U.k
    have := hkY U.k'
    omega

/-- A union of parts, each an instance of a uniform family, is a uniform family. -/
def family (F : Family wires' N' enc')
    (hD : ∀ i j, j < (U.parts i).count → (N' (U.q i j)).layers.length ≤ U.D i) :
    Family wires (U.net (N' := N')) enc where
  partnerProg := unionPartner U.k U.k' U.partP U.posP U.embP U.encP F.partnerProg
  depthProg := U.depthP
  c := unionC U.c U.d F.c F.d U.k U.k'
  d := unionD U.d F.d
  partner_eval := U.partner_eval F hD
  depth_eval i := by rw [U.depth_eval]; simp [net, Parts.union]
  partner_cost := U.partner_cost_le F
  depth_cost i := by
    have h := U.cost_le U.depthP (by simp) i []
    simp only [List.append_nil] at h
    refine h.trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) ?_))
    · unfold unionC; omega
    · unfold unionD
      have h1 : U.d ≤ max U.d 1 := le_max_left _ _
      have h2 : 1 ≤ max U.d 1 := le_max_right _ _
      have h3 : 1 ≤ max F.d 1 := le_max_right _ _
      have h4 : max U.d 1 ≤ max U.d 1 * max U.d 1 := Nat.le_mul_of_pos_right _ h2
      exact h1.trans (h4.trans (Nat.le_mul_of_pos_right _ h3))

end UnionSpec

end Uniform

end
