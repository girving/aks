module
/-
  # Computing a Family's Parameters by Programs

  `Family.recode`: a uniform family with parameters `enc i` is also uniform with parameters
  `enc' i`, given programs `ps` that compute the entries of `enc i` from `enc' i` (one program
  per entry) at polylog cost, if the entries of `enc i` are at most one bit longer than the
  wire count and `enc' i`. The new programs first run `ps` into fresh registers
  (`recodeSteps`), then call the old ones on them.
-/

public import AKS.Uniform.RestrictFamily
public import AKS.Uniform.Extend

@[expose] public section

namespace Uniform

/-- Run each program of `ps` on registers `0, …, k - 1`, writing their outputs to registers
    `j, j + 1, …`. -/
def recodeSteps (k : ℕ) : ℕ → List Prog → Prog
  | _, [] => .skip
  | j, p :: ps => .seq (.call p (regs (List.range k)) j) (recodeSteps k (j + 1) ps)

/-- `recodeSteps` keeps the registers below `j`, writes the programs' outputs from `j` on, and
    costs the programs' costs plus `k + 1` per call. -/
theorem recodeSteps_run (k : ℕ) : ∀ (ps : List Prog) (j : ℕ) (s : Store), k ≤ j →
    (∀ r < j, ((recodeSteps k j ps).run s).1 r = s r) ∧
    (List.range' j ps.length).map ((recodeSteps k j ps).run s).1 =
      ps.map (·.eval ((List.range k).map s)) ∧
    ((recodeSteps k j ps).run s).2 =
      (ps.map fun p ↦ p.cost ((List.range k).map s) + k + 1).sum + 1
  | [], j, s, _ => ⟨fun _ _ ↦ rfl, rfl, rfl⟩
  | p :: ps, j, s, hj => by
    obtain ⟨h1, h2, h3⟩ := recodeSteps_run k ps (j + 1)
      (Function.update s j (p.eval ((List.range k).map s))) (by omega)
    have hm : (List.range k).map (Function.update s j (p.eval ((List.range k).map s))) =
        (List.range k).map s := map_range_update _ _ _ _ hj
    rw [hm] at h2 h3
    simp only [recodeSteps, Prog.run_seq, Prog.run_call', regs_val, regs_cost, List.length_range]
    refine ⟨fun r hr ↦ ?_, ?_, ?_⟩
    · rw [h1 r (by omega), Function.update_of_ne (by omega)]
    · rw [List.length_cons, List.range'_succ, List.map_cons, h2, h1 j (by omega),
        Function.update_self, List.map_cons]
    · rw [h3, List.map_cons, List.sum_cons]
      omega

theorem sum_map_le_length_mul {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  have := List.sum_le_length_nsmul (l.map f) M (fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h y hy)
  simpa using this

variable {ι : Type*} {wires : ι → ℕ} {N : (i : ι) → Layered (wires i)} {enc : ι → List ℕ}

/-- The programs' costs plus the calls' overhead, at most `L (cp + k + 1) X`. -/
theorem recode_steps_le (ps : List Prog) (e : List ℕ) (k cp B dp D : ℕ) (hD : dp ≤ D)
    (hcost : ∀ p ∈ ps, p.cost e ≤ cp * (B + 1) ^ dp) :
    (ps.map fun p ↦ p.cost e + k + 1).sum ≤ ps.length * (cp + k + 1) * (B + 1) ^ D := by
  have hX1 : 1 ≤ (B + 1) ^ D := Nat.one_le_pow _ _ (by omega)
  have hX : (B + 1) ^ dp ≤ (B + 1) ^ D := Nat.pow_le_pow_right (by omega) hD
  rw [Nat.mul_assoc]
  refine sum_map_le_length_mul _ _ _ fun p hp ↦ ?_
  have h1 := (hcost p hp).trans (Nat.mul_le_mul_left cp hX)
  have h2 : k + 1 ≤ (k + 1) * (B + 1) ^ D := Nat.le_mul_of_pos_right _ hX1
  have e : (cp + k + 1) * (B + 1) ^ D = cp * (B + 1) ^ D + (k + 1) * (B + 1) ^ D := by ring
  omega

/-- An old cost bound, on parameters at most one bit longer, in the new bit length. -/
theorem recode_old_le {c d B D : ℕ} {xs : List ℕ} (hxs : (maxIn xs).size ≤ B + 1) (hd : d ≤ D) :
    c * ((maxIn xs).size + 1) ^ d ≤ 2 ^ d * c * (B + 1) ^ D :=
  (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show _ ≤ B + 2 by omega) d)).trans
    ((two_pow_bound c B d).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)))

/-- A uniform family with parameters `enc i`, run on parameters `enc' i` of length `k` from
    which the programs `ps` compute `enc i`. -/
def Family.recode (F : Family wires N enc) (k : ℕ) (enc' : ι → List ℕ)
    (hk : ∀ i, (enc' i).length = k) (ps : List Prog) (hps : ∀ i, ps.map (·.eval (enc' i)) = enc i)
    (cp dp : ℕ)
    (hcost : ∀ p ∈ ps, ∀ i, p.cost (enc' i) ≤ cp * ((maxIn (wires i :: enc' i)).size + 1) ^ dp)
    (hsz : ∀ i, ∀ x ∈ enc i, x.size ≤ (maxIn (wires i :: enc' i)).size + 1) :
    Family wires N enc' where
  partnerProg := .seq (recodeSteps k (k + 2) ps)
    (.call F.partnerProg (regs (List.range' (k + 2) ps.length) ++ [.reg k, .reg (k + 1)]) 0)
  depthProg := .seq (recodeSteps k k ps) (.call F.depthProg (regs (List.range' k ps.length)) 0)
  c := 2 ^ F.d * F.c + ps.length * (cp + k + 1) + ps.length + 5
  d := max F.d dp
  partner_eval i w τ := by
    have hki := hk i
    subst hki
    obtain ⟨h1, h2, -⟩ := recodeSteps_run (enc' i).length ps ((enc' i).length + 2)
      (Store.ofList (enc' i ++ [w.val, τ])) (by omega)
    rw [map_range_take', hps] at h2
    have hw : Store.ofList (enc' i ++ [w.val, τ]) (enc' i).length = w.val := by
      simp [Store.ofList]
    have hτ : Store.ofList (enc' i ++ [w.val, τ]) ((enc' i).length + 1) = τ := by
      simp [Store.ofList]
    show ((Prog.seq _ _).run _).1 0 = _
    rw [Prog.run_seq, Prog.run_call']
    dsimp only
    rw [Function.update_self, List.map_append, regs_val, h2]
    simp only [List.map_cons, List.map_nil, Expr.val, h1 _ (by omega : (enc' i).length < _),
      h1 _ (by omega : (enc' i).length + 1 < _), hw, hτ]
    exact F.partner_eval i w τ
  depth_eval i := by
    have hki := hk i
    subst hki
    obtain ⟨-, h2, -⟩ := recodeSteps_run (enc' i).length ps (enc' i).length
      (Store.ofList (enc' i)) le_rfl
    rw [map_range_ofList _ _ le_rfl, List.take_length, hps] at h2
    show ((Prog.seq _ _).run _).1 0 = _
    rw [Prog.run_seq, Prog.run_call']
    dsimp only
    rw [Function.update_self, regs_val, h2]
    exact F.depth_eval i
  partner_cost i w τ := by
    have hki := hk i
    subst hki
    obtain ⟨h1, h2, h3⟩ := recodeSteps_run (enc' i).length ps ((enc' i).length + 2)
      (Store.ofList (enc' i ++ [w.val, τ])) (by omega)
    rw [map_range_take', hps] at h2
    rw [map_range_take'] at h3
    have hw : Store.ofList (enc' i ++ [w.val, τ]) (enc' i).length = w.val := by
      simp [Store.ofList]
    have hτ : Store.ofList (enc' i ++ [w.val, τ]) ((enc' i).length + 1) = τ := by
      simp [Store.ofList]
    set B := (maxIn (wires i :: enc' i ++ [w.val, τ])).size
    set D := max F.d dp
    have hX1 : 1 ≤ (B + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    have hB' : (maxIn (wires i :: enc' i)).size ≤ B :=
      size_maxIn_mono fun x hx ↦ by simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto
    have hS := recode_steps_le ps (enc' i) (enc' i).length cp B dp D (le_max_right _ _)
      fun p hp ↦ (hcost p hp i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hF : F.partnerProg.cost (enc i ++ [w.val, τ]) ≤ 2 ^ F.d * F.c * (B + 1) ^ D := by
      refine (F.partner_cost i w τ).trans (recode_old_le (size_maxIn_le fun x hx ↦ ?_)
        (le_max_left _ _))
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hx
      rcases hx with h | hx | h | h
      · exact (size_le_maxIn (xs := wires i :: enc' i ++ [w.val, τ]) (by simp [h])).trans
          (Nat.le_succ _)
      · exact (hsz i x hx).trans (by omega)
      · exact (size_le_maxIn (xs := wires i :: enc' i ++ [w.val, τ]) (by simp [h])).trans
          (Nat.le_succ _)
      · exact (size_le_maxIn (xs := wires i :: enc' i ++ [w.val, τ]) (by simp [h])).trans
          (Nat.le_succ _)
    show ((Prog.seq _ _).run _).2 ≤ _
    rw [Prog.run_seq, Prog.run_call']
    dsimp only
    rw [List.map_append, regs_val, h2, h3]
    simp only [List.map_cons, List.map_nil, Expr.val, h1 _ (by omega : (enc' i).length < _),
      h1 _ (by omega : (enc' i).length + 1 < _), hw, hτ]
    simp only [List.map_append, List.sum_append, regs_cost, List.length_range', List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    have hL : ps.length + 5 ≤ (ps.length + 5) * (B + 1) ^ D := Nat.le_mul_of_pos_right _ hX1
    have e : (2 ^ F.d * F.c + ps.length * (cp + (enc' i).length + 1) + ps.length + 5) *
        (B + 1) ^ D = 2 ^ F.d * F.c * (B + 1) ^ D +
          ps.length * (cp + (enc' i).length + 1) * (B + 1) ^ D + (ps.length + 5) * (B + 1) ^ D := by
      ring
    rw [e]
    omega
  depth_cost i := by
    have hki := hk i
    subst hki
    obtain ⟨-, h2, h3⟩ := recodeSteps_run (enc' i).length ps (enc' i).length
      (Store.ofList (enc' i)) le_rfl
    rw [map_range_ofList _ _ le_rfl, List.take_length, hps] at h2
    rw [map_range_ofList _ _ le_rfl, List.take_length] at h3
    set B := (maxIn (wires i :: enc' i)).size
    set D := max F.d dp
    have hX1 : 1 ≤ (B + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    have hS := recode_steps_le ps (enc' i) (enc' i).length cp B dp D (le_max_right _ _)
      fun p hp ↦ hcost p hp i
    have hF : F.depthProg.cost (enc i) ≤ 2 ^ F.d * F.c * (B + 1) ^ D := by
      refine (F.depth_cost i).trans (recode_old_le (size_maxIn_le fun x hx ↦ ?_)
        (le_max_left _ _))
      rcases List.mem_cons.mp hx with h | hx
      · exact (size_le_maxIn (xs := wires i :: enc' i) (by simp [h])).trans (Nat.le_succ _)
      · exact hsz i x hx
    show ((Prog.seq _ _).run _).2 ≤ _
    rw [Prog.run_seq, Prog.run_call']
    dsimp only
    rw [regs_val, h2, h3, regs_cost, List.length_range']
    have hL : ps.length + 5 ≤ (ps.length + 5) * (B + 1) ^ D := Nat.le_mul_of_pos_right _ hX1
    have e : (2 ^ F.d * F.c + ps.length * (cp + (enc' i).length + 1) + ps.length + 5) *
        (B + 1) ^ D = 2 ^ F.d * F.c * (B + 1) ^ D +
          ps.length * (cp + (enc' i).length + 1) * (B + 1) ^ D + (ps.length + 5) * (B + 1) ^ D := by
      ring
    rw [e]
    omega

end Uniform

end
