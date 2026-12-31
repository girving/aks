module
/-
  # The Cost of the Block Programs

  `block_cost_le`: on inputs `[q, R] ++ xs`, each helper program of an LPS block round `s`
  (`AKS/Uniform/BlockProgs.lean`), and a program returning a literal `D`, costs at most
  `blockC p s m (K + 1)^3 (b + 1)^3`, where `b` is the bit length of the largest of
  `R (q + 1), q, R` and `xs`, and every literal is below `2^K`.
-/

public import AKS.Uniform.BlockProgs

@[expose] public section

namespace Uniform

/-- The cost constant of round `s`'s helper programs, with a list of `m` entries. -/
def blockC (p : ℕ → ℕ) (s m : ℕ) : ℕ := routeC p s + 10 ^ 7 * (m + 1)

variable {S : ℕ} {σ : Store}

theorem smallCost_le_cube (S : ℕ) : smallCost S ≤ 10 ^ 6 * (S + 1) ^ 3 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem set_cost_le (hS : 1 ≤ S) (hσ : Bnd S σ) {i : ℕ} {e : Expr} (he : e.Tiny S) :
    ((Prog.set i e).run σ).2 ≤ smallCost S + 1 := by
  rw [Prog.run_set]; have := Expr.tiny_cost hS hσ he; dsimp only; omega

theorem Bnd.mono {b : ℕ} (h : Bnd b σ) (hb : b ≤ S) : Bnd S σ :=
  fun j ↦ (h j).trans_le (Nat.pow_le_pow_right (by norm_num) hb)

theorem bnd_ofList_maxIn (W : ℕ) (ys : List ℕ) : Bnd (maxIn (W :: ys)).size (Store.ofList ys) :=
  ofList_lt fun _ hy ↦
    (le_maxIn (List.mem_cons_of_mem _ hy)).trans_lt (Nat.lt_size_self _)

theorem tiny_colE (h2 : 2 ≤ 2 ^ S) (x : ℕ) : (colE x).Tiny S :=
  ⟨by simp [colE, Expr.nodes], by simp only [colE, Expr.maxLit]; omega⟩

theorem tiny_rowE (h2 : 2 ≤ 2 ^ S) (x : ℕ) : (rowE x).Tiny S :=
  ⟨by simp [rowE, Expr.nodes], by simp only [rowE, Expr.maxLit]; omega⟩

theorem selProg_cost (hS : 1 ≤ S) : ∀ (es : List (Option ℕ)) (σ : Store), Bnd S σ →
    (∀ c, some c ∈ es → c < 2 ^ S) →
    ((selProg es).run σ).2 ≤ (2 * es.length + 1) * (smallCost S + 1) ∧
      Bnd S ((selProg es).run σ).1
  | [], σ, hσ, _ => by
    have h := set_step hS hσ (i := 0) (tiny_lit (c := 0) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    exact ⟨h.1.trans (by simp), h.2⟩
  | e :: es, σ, hσ, hes => by
    have hv : (selE e).val σ < 2 ^ S := by
      rw [selE_val]
      cases e with
      | none => exact hσ 1
      | some c => exact hes c List.mem_cons_self
    have htiny : (selE e).Tiny S := by
      cases e with
      | none => exact tiny_reg 1
      | some c => exact tiny_lit (hes c List.mem_cons_self)
    have h3 := set_step hS hσ (i := 3) (tiny_sub_one hS 3)
      (by simp only [Expr.val]; exact lt_of_le_of_lt (Nat.sub_le _ _) (hσ 3))
    have ih := selProg_cost hS es _ h3.2 fun c hc ↦ hes c (List.mem_cons_of_mem _ hc)
    have hp := set_step hS hσ (i := 0) htiny hv
    have hr := seq_step h3 ih
    have hi := ite_step hS hσ (c := .eq (.reg 3) (.lit 0))
      (A := (2 * es.length + 2) * (smallCost S + 1)) (tiny_eq_zero 3)
      ⟨hp.1.trans (by nlinarith), hp.2⟩ ⟨hr.1.trans (by nlinarith), hr.2⟩
    exact ⟨hi.1.trans (by simp only [List.length_cons]; nlinarith), hi.2⟩

variable {q R : ℕ}

theorem blockPartP_cost (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp4 : ∀ k, p k % 4 = 1)
    [Fact q.Prime] (hpq : ∀ k, p k ≠ q) (h5 : q % 8 = 5) (s : ℕ) (hs : s < 2 ^ S)
    (hqS : q + 1 < 2 ^ S) (xs : List ℕ) (hσ : Bnd S (Store.ofList ([q, R] ++ xs))) :
    (blockPartP p s).cost ([q, R] ++ xs) ≤ routeC p s * (S + 1) ^ 3 + 5 * smallCost S + 2 := by
  set σ := Store.ofList ([q, R] ++ xs)
  have h2 : 2 ≤ 2 ^ S := by omega
  have hS : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · rw [h] at h2; simp at h2
    · exact h
  have hm : ([.reg 0, colE 2, rowE 2, .lit s] : List Expr).map (·.val σ) =
      [q, (⟨σ 2 % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)).val,
        (⟨σ 2 / (q + 1), Nat.lt_succ_self _⟩ : Fin (σ 2 / (q + 1) + 1)).val, s] := rfl
  have hc := call_step hS hσ (P := routeInvProg p s) (dst := 3) (C := routeC p s * (S + 1) ^ 3)
    (args := [.reg 0, colE 2, rowE 2, .lit s])
    (tiny_cons (tiny_reg 0) (tiny_cons (tiny_colE h2 2) (tiny_cons (tiny_rowE h2 2)
      (tiny_cons (tiny_lit hs) tiny_nil))))
    (by rw [hm]; exact routeInvProg_cost p hp hp4 hpq h5 (by omega) s le_rfl hs _
          ((Nat.div_le_self _ _).trans_lt (hσ 2)) _)
    (by rw [hm, routeInvProg_eval p hp hp4 hpq h5 s le_rfl]; exact (Fin.isLt _).trans hqS)
  have hset := set_cost_le (i := 0) hS hc.2 (e := .add (.reg 3) (.lit 1))
    ⟨by simp [Expr.nodes], by simp only [Expr.maxLit]; omega⟩
  show ((Prog.seq _ _).run σ).2 ≤ _
  rw [Prog.run_seq]
  simp only [List.length_cons, List.length_nil] at hc
  dsimp only
  omega

theorem blockEmbP_cost (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp4 : ∀ k, p k % 4 = 1)
    [Fact q.Prime] (hpq : ∀ k, p k ≠ q) (h5 : q % 8 = 5) (s : ℕ) (hs : s < 2 ^ S)
    (hqS : q + 1 < 2 ^ S) (xs : List ℕ) (hσ : Bnd S (Store.ofList ([q, R] ++ xs))) :
    (blockEmbP p s).cost ([q, R] ++ xs) ≤ routeC p s * (S + 1) ^ 3 + 5 * smallCost S + 2 := by
  set σ := Store.ofList ([q, R] ++ xs)
  have h2 : 2 ≤ 2 ^ S := by omega
  have hS : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · rw [h] at h2; simp at h2
    · exact h
  have hm : ([.reg 0, colE 2, .reg 3, .lit s] : List Expr).map (·.val σ) =
      [q, (⟨σ 2 % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)).val,
        (⟨σ 3, Nat.lt_succ_self _⟩ : Fin (σ 3 + 1)).val, s] := rfl
  have hc := call_step hS hσ (P := routeProg p s) (dst := 4) (C := routeC p s * (S + 1) ^ 3)
    (args := [.reg 0, colE 2, .reg 3, .lit s])
    (tiny_cons (tiny_reg 0) (tiny_cons (tiny_colE h2 2) (tiny_cons (tiny_reg 3)
      (tiny_cons (tiny_lit hs) tiny_nil))))
    (by rw [hm]; exact routeProg_cost p hp hp4 hpq h5 (by omega) s le_rfl hs _ (hσ 3) _)
    (by rw [hm, routeProg_eval p hp hp4 hpq h5 s le_rfl]; exact (Fin.isLt _).trans hqS)
  have hset := set_cost_le (i := 0) hS hc.2
    (e := .add (.reg 4) (.mul (.add (.reg 0) (.lit 1)) (.reg 3)))
    ⟨by simp [Expr.nodes], by simp only [Expr.maxLit]; omega⟩
  show ((Prog.seq _ _).run σ).2 ≤ _
  rw [Prog.run_seq]
  simp only [List.length_cons, List.length_nil] at hc
  dsimp only
  omega

theorem cube_shift (b K : ℕ) : (b + K + 1) ^ 3 ≤ (K + 1) ^ 3 * (b + 1) ^ 3 := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) 3

/-- Every helper program of round `s`, and a literal `D`, cost at most
    `blockC p s m (K + 1)^3 (b + 1)^3`. -/
theorem block_cost_le (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp4 : ∀ k, p k % 4 = 1)
    [Fact q.Prime] (hpq : ∀ k, p k ≠ q) (h5 : q % 8 = 5) (s : ℕ) (es : List (Option ℕ))
    (D K : ℕ) (hK : s + 1 ≤ K) (hes : ∀ c, some c ∈ es → c < 2 ^ K) (hD : D < 2 ^ K) :
    ∀ P ∈ [blockPartP p s, blockPosP, selProg es, blockEmbP p s, .set 0 (.lit D)], ∀ xs,
      P.cost ([q, R] ++ xs) ≤ blockC p s es.length * (K + 1) ^ 3 *
        ((maxIn (R * (q + 1) :: [q, R] ++ xs)).size + 1) ^ 3 := by
  intro P hP xs
  set b := (maxIn (R * (q + 1) :: [q, R] ++ xs)).size
  set S := b + K
  have hKS : 2 ^ K ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hσ : Bnd S (Store.ofList ([q, R] ++ xs)) := (bnd_ofList_maxIn (R * (q + 1)) _).mono (Nat.le_add_right _ _)
  have h2 : 2 ≤ 2 ^ S := by
    have := Nat.lt_two_pow_self (n := K); omega
  have hS : 1 ≤ S := by omega
  have hs : s < 2 ^ S := by have := Nat.lt_two_pow_self (n := s); have := Nat.pow_le_pow_right (n := 2) (by norm_num) hK; omega
  have hqS : q + 1 < 2 ^ S := by
    have hq : q < 2 ^ b := (le_maxIn (by simp)).trans_lt (Nat.lt_size_self _)
    have : 2 ^ (b + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.pow_succ] at this; omega
  have hsc := smallCost_le_cube S
  have hX : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hcube : (S + 1) ^ 3 ≤ (K + 1) ^ 3 * (b + 1) ^ 3 := cube_shift b K
  have hgoal : ∀ A, A ≤ blockC p s es.length * (S + 1) ^ 3 →
      A ≤ blockC p s es.length * (K + 1) ^ 3 * (b + 1) ^ 3 := fun A h ↦ by
    rw [Nat.mul_assoc]; exact h.trans (Nat.mul_le_mul_left _ hcube)
  have hm1 : (S + 1) ^ 3 ≤ (es.length + 1) * (S + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  have hC : blockC p s es.length * (S + 1) ^ 3 =
      routeC p s * (S + 1) ^ 3 + 10 ^ 7 * ((es.length + 1) * (S + 1) ^ 3) := by
    unfold blockC; ring
  apply hgoal
  rw [hC]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · have := blockPartP_cost p hp hp4 hpq h5 s hs hqS xs hσ; omega
  · have := set_cost_le (i := 0) hS hσ (tiny_rowE h2 2)
    show ((Prog.set _ _).run _).2 ≤ _; omega
  · have h := (selProg_cost hS es _ hσ fun c hc ↦ (hes c hc).trans_le hKS).1
    have h' : (2 * es.length + 1) * (smallCost S + 1) ≤
        10 ^ 7 * ((es.length + 1) * (S + 1) ^ 3) := by nlinarith
    exact (h.trans h').trans (Nat.le_add_left _ _)
  · have := blockEmbP_cost p hp hp4 hpq h5 s hs hqS xs hσ; omega
  · have := set_cost_le (i := 0) hS hσ (tiny_lit (hD.trans_le hKS))
    show ((Prog.set _ _).run _).2 ≤ _; omega

end Uniform

end
