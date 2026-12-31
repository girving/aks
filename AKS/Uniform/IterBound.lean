module
/-
  # Stage Bounds for Iterated Families

  A `StageFamily` is a uniform family of the stages `L i s`, `s < T i`, with parameters
  `enc i ++ [s]`. When `T i ≤ C (b + 1)^eT`, a stage's parameter `s` is at most that, so its
  programs cost at most `iterG F C (b + 1)^(iterH F eT)` (`Family.stage_depth_le`,
  `Family.stage_partner_le`). `iterC`, `iterD`: the constants of the iterated family.
-/

public import AKS.Uniform.IterCost

@[expose] public section

namespace Uniform

variable {ι : Type*} {wires : ι → ℕ} {enc : ι → List ℕ}

/-- The stages `s < T i` of the indices `i`. -/
abbrev StageIdx (T : ι → ℕ) := {p : ι × ℕ // p.2 < T p.1}

/-- A uniform family of the stages `L i s`, `s < T i`, with parameters `enc i ++ [s]`. -/
abbrev StageFamily (wires : ι → ℕ) (L : (i : ι) → ℕ → Layered (wires i)) (enc : ι → List ℕ)
    (T : ι → ℕ) :=
  Family (fun p : StageIdx T ↦ wires p.1.1) (fun p ↦ L p.1.1 p.1.2) (fun p ↦ enc p.1.1 ++ [p.1.2])

variable {L : (i : ι) → ℕ → Layered (wires i)} {T : ι → ℕ}

/-- The stage cost constant: a stage costs at most `iterG F C (b + 1)^(iterH F eT)`. -/
def iterG (F : StageFamily wires L enc T) (C : ℕ) : ℕ := F.c * (C + 1) ^ F.d

/-- The stage cost degree. -/
def iterH (F : StageFamily wires L enc T) (eT : ℕ) : ℕ := max eT 1 * max F.d 1

/-- The constant of the iterated family. -/
def iterC (F : StageFamily wires L enc T) (cT C k : ℕ) : ℕ :=
  cT + C * (3 * iterG F C + 4 * C + k + 35) + iterG F C + C + 3 * k + 24

/-- The degree of the iterated family. -/
def iterD (F : StageFamily wires L enc T) (dT eT : ℕ) : ℕ := max dT (eT + iterH F eT)

/-! **Size bounds** -/

theorem size_maxIn_le_of {M : ℕ} {ys : List ℕ} (h : ∀ x ∈ ys, x.size ≤ M) : (maxIn ys).size ≤ M :=
  Nat.size_le.mpr (Nat.lt_of_le_pred (Nat.two_pow_pos M)
    (maxIn_le fun x hx ↦ Nat.le_pred_of_lt (Nat.size_le.mp (h x hx))))

theorem pow_le_pow_of_le {X p q : ℕ} (hX : 1 ≤ X) (h : p ≤ q) : X ^ p ≤ X ^ q :=
  Nat.pow_le_pow_right hX h

/-- Inputs of size at most `B + C (B + 1)^eT` cost polynomially in `B`. -/
theorem stage_pow_le (B C eT d : ℕ) {zs : List ℕ} (hz : ∀ x ∈ zs, x.size ≤ B + C * (B + 1) ^ eT) :
    ((maxIn zs).size + 1) ^ d ≤ (C + 1) ^ d * (B + 1) ^ (max eT 1 * max d 1) := by
  have hX : 1 ≤ B + 1 := by omega
  have h1 : B + 1 ≤ (B + 1) ^ max eT 1 := Nat.le_self_pow (by omega) _
  have h2 : (B + 1) ^ eT ≤ (B + 1) ^ max eT 1 := pow_le_pow_of_le hX (le_max_left _ _)
  have h3 : (maxIn zs).size + 1 ≤ (C + 1) * (B + 1) ^ max eT 1 := by
    have := size_maxIn_le_of hz
    have := Nat.mul_le_mul_left C h2
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc ((maxIn zs).size + 1) ^ d ≤ ((C + 1) * (B + 1) ^ max eT 1) ^ d := Nat.pow_le_pow_left h3 d
    _ = (C + 1) ^ d * (B + 1) ^ (max eT 1 * d) := by rw [mul_pow, ← pow_mul]
    _ ≤ (C + 1) ^ d * (B + 1) ^ (max eT 1 * max d 1) :=
      Nat.mul_le_mul_left _ (pow_le_pow_of_le hX (Nat.mul_le_mul_left _ (le_max_left _ _)))

theorem stage_size_le {C eT : ℕ}
    (hT : ∀ i, T i ≤ C * ((maxIn (wires i :: enc i)).size + 1) ^ eT) {B : ℕ} {j : ι} (hB : (maxIn (wires j :: enc j)).size ≤ B) {s : ℕ}
    (hs : s < T j) : s.size ≤ B + C * (B + 1) ^ eT := by
  have h1 : s.size ≤ s := Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 := hT j
  have h3 : C * ((maxIn (wires j :: enc j)).size + 1) ^ eT ≤ C * (B + 1) ^ eT :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  omega

/-- A sum of `l.length` numbers of bit length at most `S`. -/
theorem size_sum_le (l : List ℕ) (S : ℕ) (h : ∀ x ∈ l, x.size ≤ S) :
    l.sum.size ≤ l.length.size + S + 1 := by
  have h1 : l.sum ≤ l.length * 2 ^ S := by
    have := List.sum_le_length_nsmul l (2 ^ S) fun x hx ↦ (Nat.size_le.mp (h x hx)).le
    simpa using this
  have h2 := size_mul_le l.length (2 ^ S)
  rw [Nat.size_pow] at h2
  exact (Nat.size_le_size h1).trans (by omega)

namespace Family

variable (F : StageFamily wires L enc T) {C eT : ℕ}
  (hT : ∀ i, T i ≤ C * ((maxIn (wires i :: enc i)).size + 1) ^ eT)
include hT

/-- A stage's depth program: cost and output size. -/
theorem stage_depth_le {B : ℕ} (j : ι) (hB : (maxIn (wires j :: enc j)).size ≤ B) (s : ℕ)
    (hs : s < T j) :
    F.depthProg.cost (enc j ++ [s]) ≤ iterG F C * (B + 1) ^ iterH F eT ∧
      (F.depthProg.eval (enc j ++ [s])).size ≤ (C + 1 + iterG F C) * (B + 1) ^ iterH F eT := by
  have hz : ∀ x ∈ wires j :: (enc j ++ [s]), x.size ≤ B + C * (B + 1) ^ eT := by
    intro x hx
    have hs' := stage_size_le hT hB hs
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact (size_le_maxIn (by simp)).trans (hB.trans (Nat.le_add_right _ _))
    · exact (size_le_maxIn (List.mem_cons_of_mem _ hx)).trans (hB.trans (Nat.le_add_right _ _))
    · exact hs'
  have hc : F.depthProg.cost (enc j ++ [s]) ≤ iterG F C * (B + 1) ^ iterH F eT := by
    have h := F.depth_cost ⟨(j, s), hs⟩
    have hp := stage_pow_le B C eT F.d hz
    unfold iterG iterH
    calc F.depthProg.cost (enc j ++ [s]) ≤ F.c * ((C + 1) ^ F.d * (B + 1) ^ (max eT 1 * max F.d 1)) :=
          h.trans (Nat.mul_le_mul_left _ hp)
      _ = _ := by ring
  refine ⟨hc, ?_⟩
  have hX : 1 ≤ (B + 1) ^ iterH F eT := Nat.one_le_pow _ _ (by omega)
  have hBX : B + 1 ≤ (B + 1) ^ iterH F eT :=
    Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) _
  have heX : (B + 1) ^ eT ≤ (B + 1) ^ iterH F eT :=
    pow_le_pow_of_le (by omega) ((le_max_left eT 1).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hsz := Prog.size_eval_le F.depthProg (enc j ++ [s]) (B + C * (B + 1) ^ eT)
    fun x hx ↦ hz x (List.mem_cons_of_mem _ hx)
  have := Nat.mul_le_mul_left C heX
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- A stage's partner program costs at most `iterG F C (B + 1)^(iterH F eT)`. -/
theorem stage_partner_le {B : ℕ} (j : ι) (hB : (maxIn (wires j :: enc j)).size ≤ B) (s : ℕ)
    (hs : s < T j) (w : Fin (wires j)) (hw : w.val.size ≤ B) (r : ℕ) (hr : r.size ≤ B) :
    F.partnerProg.cost (enc j ++ [s] ++ [w.val, r]) ≤ iterG F C * (B + 1) ^ iterH F eT := by
  have hz : ∀ x ∈ wires j :: (enc j ++ [s]) ++ [w.val, r], x.size ≤ B + C * (B + 1) ^ eT := by
    intro x hx
    have hs' := stage_size_le hT hB hs
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | (hx | rfl) | rfl | rfl
    · exact (size_le_maxIn (by simp)).trans (hB.trans (Nat.le_add_right _ _))
    · exact (size_le_maxIn (List.mem_cons_of_mem _ hx)).trans (hB.trans (Nat.le_add_right _ _))
    · exact hs'
    · exact hw.trans (Nat.le_add_right _ _)
    · exact hr.trans (Nat.le_add_right _ _)
  have h := F.partner_cost ⟨(j, s), hs⟩ w r
  have hp := stage_pow_le B C eT F.d hz
  unfold iterG iterH
  calc F.partnerProg.cost (enc j ++ [s] ++ [w.val, r]) ≤
        F.c * ((C + 1) ^ F.d * (B + 1) ^ (max eT 1 * max F.d 1)) :=
        h.trans (Nat.mul_le_mul_left _ hp)
    _ = _ := by ring

end Family

end Uniform

end
