module
/-
  # The LPS Column Map as a Program

  `colProg L`: from inputs `q, v, i`, the point `index q (matrix q L[i] *ᵥ point q v)` of the
  projective line over `ZMod q`, i.e. the neighbor of `v` along port `i` of the LPS graph when
  `L = LPS.shellList p` (`colProg_eval`). It takes the square root of `-1` as
  `min r (q - r)` with `r = 2^((q - 1)/4)` (`LPS.residue_eq`, for `q ≡ 5 mod 8`), looks up
  the port's quaternion in the fixed list `L`, multiplies, and inverts by Fermat's little
  theorem.
-/
public import AKS.Uniform.PowMod
public import AKS.Uniform.SqrtNegOne
public import AKS.Uniform.LPSEntry
public import AKS.Graph.LPS

@[expose] public section

namespace Uniform

open LPS Matrix

/-! **The square root of `-1`** -/

/-- `sqrtNegOne q` from input `q`. -/
def sqrtProg : Prog :=
  .seq (.call powModProg [.lit 2, .div (.sub (.reg 0) (.lit 1)) (.lit 4), .reg 0] 1)
    (.ite (.lt (.reg 1) (.sub (.reg 0) (.reg 1))) (.set 0 (.reg 1)) (.set 0 (.sub (.reg 0) (.reg 1))))

theorem sqrtProg_eval {q : ℕ} (hq : 0 < q) : sqrtProg.eval [q] = sqrtNegOne q := by
  simp only [Prog.eval, sqrtProg, Prog.run_seq, Prog.run_call', List.map_cons, List.map_nil,
    Expr.val, Store.ofList, List.getD_cons_zero]
  rw [show (powModProg.run (Store.ofList [2, (q - 1) / 4, q])).1 0 = 2 ^ ((q - 1) / 4) % q
    from powModProg_eval hq]
  unfold sqrtNegOne rootTwo
  have h0 : Store.ofList [q] 0 = q := rfl
  simp only [Prog.run_ite, Expr.val, Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1
    by omega), Store.ofList, List.getD_cons_zero]
  by_cases h : 2 ^ ((q - 1) / 4) % q < q - 2 ^ ((q - 1) / 4) % q
  · simp [h, Expr.val, Prog.run]; omega
  · simp [h, Expr.val, Prog.run, h0]; omega

/-! **The matrix times the point** -/

/-- Row `0` of the matrix times the point, mod `q`. Registers: `0 = q`, `3 = s`, `4 … 7` the
    quaternion `a, b, c, d` mod `q`, `8, 9` the point. -/
def row0E : Expr :=
  .mod (.add (.mul (.add (.reg 4) (.mul (.reg 7) (.reg 3))) (.reg 8))
    (.mul (.add (.reg 6) (.sub (.mul (.reg 0) (.reg 0)) (.mul (.reg 5) (.reg 3)))) (.reg 9))) (.reg 0)

/-- Row `1`. -/
def row1E : Expr :=
  .mod (.add (.mul (.sub (.mul (.reg 0) (.reg 0)) (.add (.reg 6) (.mul (.reg 5) (.reg 3)))) (.reg 8))
    (.mul (.add (.reg 4) (.sub (.mul (.reg 0) (.reg 0)) (.mul (.reg 7) (.reg 3)))) (.reg 9))) (.reg 0)

variable {q : ℕ}

theorem row0E_val (σ : Store) (h0 : σ 0 = q) (h3 : σ 3 < q) (h5 : σ 5 < q) :
    row0E.val σ = ((((σ 4 : ZMod q) + σ 7 * σ 3) * σ 8 + ((σ 6 : ZMod q) - σ 5 * σ 3) * σ 9) :
      ZMod q).val := by
  have hb : σ 5 * σ 3 ≤ σ 0 * σ 0 := Nat.mul_le_mul (by omega) (by omega)
  simp only [row0E, Expr.val]
  rw [h0, ← ZMod.val_natCast]
  congr 1
  rw [h0] at hb
  push_cast [Nat.cast_sub hb, ZMod.natCast_self]
  ring

theorem row1E_val (σ : Store) (h0 : σ 0 = q) (h3 : σ 3 < q) (h5 : σ 5 < q) (h6 : σ 6 < q)
    (h7 : σ 7 < q) :
    row1E.val σ = (((-(σ 6 : ZMod q) - σ 5 * σ 3) * σ 8 + ((σ 4 : ZMod q) - σ 7 * σ 3) * σ 9) :
      ZMod q).val := by
  have hb : σ 6 + σ 5 * σ 3 ≤ σ 0 * σ 0 := by
    rw [h0]; nlinarith
  have hd : σ 7 * σ 3 ≤ σ 0 * σ 0 := Nat.mul_le_mul (by omega) (by omega)
  simp only [row1E, Expr.val]
  rw [h0, ← ZMod.val_natCast]
  congr 1
  rw [h0] at hb hd
  push_cast [Nat.cast_sub hb, Nat.cast_sub hd, ZMod.natCast_self]
  ring

/-! **The column map** -/

/-- Quaternion coordinates. -/
def qa (t : ℤ × ℤ × ℤ × ℤ) : ℤ := t.1
def qb (t : ℤ × ℤ × ℤ × ℤ) : ℤ := t.2.1
def qc (t : ℤ × ℤ × ℤ × ℤ) : ℤ := t.2.2.1
def qd (t : ℤ × ℤ × ℤ × ℤ) : ℤ := t.2.2.2

/-- From inputs `q, v, i`: `3 = s`, `4 … 7` the quaternion `L[i]` mod `q`, `8, 9` the point `v`. -/
def colPre (L : List (ℤ × ℤ × ℤ × ℤ)) : Prog :=
  .seq (.call sqrtProg [.reg 0] 3)
  (.seq (.call (entryProg qa L) [.reg 0, .reg 2] 4)
  (.seq (.call (entryProg qb L) [.reg 0, .reg 2] 5)
  (.seq (.call (entryProg qc L) [.reg 0, .reg 2] 6)
  (.seq (.call (entryProg qd L) [.reg 0, .reg 2] 7)
  (.ite (.lt (.reg 1) (.reg 0)) (.seq (.set 8 (.reg 1)) (.set 9 (.lit 1)))
    (.seq (.set 8 (.lit 1)) (.set 9 (.lit 0))))))))

/-- The two rows, the inverse of row `1` by Fermat, and the point of the projective line. -/
def colPost : Prog :=
  .seq (.set 10 row0E)
  (.seq (.set 11 row1E)
  (.seq (.call powModProg [.reg 11, .sub (.reg 0) (.lit 2), .reg 0] 12)
  (.ite (.eq (.reg 11) (.lit 0)) (.set 0 (.reg 0)) (.set 0 (.mod (.mul (.reg 10) (.reg 12)) (.reg 0))))))

/-- `index q (matrix q L[i] *ᵥ point q v)` from inputs `q, v, i`. -/
def colProg (L : List (ℤ × ℤ × ℤ × ℤ)) : Prog := .seq (colPre L) colPost

theorem colPre_facts (L : List (ℤ × ℤ × ℤ × ℤ)) (hq : 0 < q) {v i : ℕ} (hi : i < L.length) :
    let σ := ((colPre L).run (Store.ofList [q, v, i])).1
    σ 0 = q ∧ σ 3 = sqrtNegOne q ∧ σ 4 = (qa L[i] : ZMod q).val ∧
      σ 5 = (qb L[i] : ZMod q).val ∧ σ 6 = (qc L[i] : ZMod q).val ∧
      σ 7 = (qd L[i] : ZMod q).val ∧ σ 8 = (if v < q then v else 1) ∧
      σ 9 = (if v < q then 1 else 0) := by
  intro σ
  have h0 : Store.ofList [q, v, i] 0 = q := rfl
  have h1 : Store.ofList [q, v, i] 1 = v := rfl
  have h2 : Store.ofList [q, v, i] 2 = i := rfl
  have es := sqrtProg_eval hq
  have ea := entryProg_eval qa L hq hi
  have eb := entryProg_eval qb L hq hi
  have ec := entryProg_eval qc L hq hi
  have ed := entryProg_eval qd L hq hi
  by_cases hv : v < q
  · simp [σ, colPre, Prog.run_call', Expr.val, Prog.run_ite, h0, h1, h2, es, ea, eb, ec, ed, hv]
  · simp [σ, colPre, Prog.run_call', Expr.val, Prog.run_ite, h0, h1, h2, es, ea, eb, ec, ed, hv]

theorem pow_sub_two_eq_inv [Fact q.Prime] {z : ZMod q} (hz : z ≠ 0) : z ^ (q - 2) = z⁻¹ := by
  have h := ZMod.pow_card_sub_one_eq_one hz
  have h2 := (Fact.out : q.Prime).two_le
  rw [show q - 1 = q - 2 + 1 by omega, pow_succ] at h
  exact eq_inv_of_mul_eq_one_left h

theorem colProg_eval (L : List (ℤ × ℤ × ℤ × ℤ)) [Fact q.Prime] (h5 : q % 8 = 5) {v i : ℕ}
    (hv : v < q + 1) (hi : i < L.length) :
    (colProg L).eval [q, v, i] = (index q (matrix q L[i] *ᵥ point q ⟨v, hv⟩)).val := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  obtain ⟨h0, h3, h4, h5', h6, h7, h8, h9⟩ := colPre_facts L hq (v := v) hi
  simp only [Prog.eval, colProg, Prog.run_seq]
  set σ := ((colPre L).run (Store.ofList [q, v, i])).1
  set W := matrix q L[i] *ᵥ point q ⟨v, hv⟩
  have hs := sqrtNegOne_lt h5 (q := q)
  have hres : (residue q / q : ℕ) = 0 ∧ (residue q % q : ℕ) = sqrtNegOne q := by
    rw [residue_eq h5, Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs]; exact ⟨rfl, rfl⟩
  have w0 : row0E.val σ = (W 0).val := by
    rw [row0E_val σ h0 (by rw [h3]; exact hs) (by rw [h5']; exact ZMod.val_lt _)]
    congr 1
    rw [h3, h4, h5', h6, h7, h8, h9]
    by_cases hvq : v < q
    · simp [W, matrix, point, hres, qa, qb, qc, qd, hvq]
      ring
    · simp [W, matrix, point, hres, qa, qb, qc, qd, hvq]
  have w1 : row1E.val σ = (W 1).val := by
    rw [row1E_val σ h0 (by rw [h3]; exact hs) (by rw [h5']; exact ZMod.val_lt _)
      (by rw [h6]; exact ZMod.val_lt _) (by rw [h7]; exact ZMod.val_lt _)]
    congr 1
    rw [h3, h4, h5', h6, h7, h8, h9]
    by_cases hvq : v < q
    · simp [W, matrix, point, hres, qa, qb, qc, qd, hvq]
      ring
    · simp [W, matrix, point, hres, qa, qb, qc, qd, hvq]
      ring
  set σ₁ := Function.update σ 10 (row0E.val σ)
  have w1' : row1E.val σ₁ = (W 1).val := by
    rw [← w1]; simp [σ₁, row1E, Expr.val]
  set σ₂ := Function.update σ₁ 11 (row1E.val σ₁)
  have g0 : σ₂ 0 = q := by simp [σ₂, σ₁, h0]
  have g10 : σ₂ 10 = (W 0).val := by simp [σ₂, σ₁, w0]
  have g11 : σ₂ 11 = (W 1).val := by simp [σ₂, w1']
  simp only [colPost, Prog.run_seq, Prog.run_set]
  rw [show Function.update (Function.update σ 10 (row0E.val σ)) 11
    (row1E.val (Function.update σ 10 (row0E.val σ))) = σ₂ from rfl, Prog.run_call']
  simp only [List.map_cons, List.map_nil, Expr.val, g0, g11, powModProg_eval hq, Prog.run_ite]
  have : NeZero q := ⟨hq.ne'⟩
  unfold index
  by_cases hw : W 1 = 0
  · simp [Prog.run, Expr.val, g0, g11, hw]
  · have h1 : (W 1).val ≠ 0 := fun h ↦ hw ((ZMod.val_eq_zero _).mp h)
    simp [Prog.run, Expr.val, g0, g10, g11, h1, hw]
    rw [← ZMod.val_cast_of_lt (Nat.mod_lt _ hq)]
    congr 1
    push_cast [ZMod.natCast_mod, ZMod.natCast_zmod_val]
    rw [pow_sub_two_eq_inv hw]

end Uniform

end
