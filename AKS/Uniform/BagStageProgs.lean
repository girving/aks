module
/-
  # One Stage of the Bag Tree: the Union's Programs and Their Values

  The programs of the union over the bags (`UnionSpec`, `UnionFamily.lean`) on inputs `[k, t, …]`,
  at `seiferasParams`. Each runs its core only on valid inputs (a guard), so its cost is bounded
  on every input:
  - `partP` on `[k, t, w]`: the part of wire `w` plus one (`2^l + x` for bag `(l, x)`) if `w`'s
    rank is below `2 ⌊s / 2⌋`, else `0`, from the placement oracle;
  - `posP` on `[k, t, w]`: `w`'s rank in its bag;
  - `encP` on `[k, t, j, r]`: the `r`-th input `[m, a, b]` of part `j`'s separator (`lvlParam` on
    `[k, t, l, r]` for its level `l`; `selL`);
  - `embP` on `[k, t, j, a]`: part `j`'s wire `a`, by the inverse oracle `invProg`.

  The values: `encP_eval` unconditionally, and `partP_eval`, `posP_eval`, `embP_eval` given
  `PlaceCorrect seiferasParams k t` (`BagPlace.lean`).
-/

public import AKS.Uniform.BagStageEquiv
public import AKS.Uniform.BagStageInvProg
public import AKS.Uniform.BagPlaceSeiferas
public import AKS.Uniform.Lib

@[expose] public section

namespace Uniform

namespace BagStage

open Finset BagPlace

/-! **Programs** -/

/-- The level `(j + 1).size − 1` of part `j` in register `i`. -/
def lvlE (i : ℕ) : Expr := .sub (.size (.add (.reg i) (.lit 1))) (.lit 1)

/-- `w < 2^k`, for `k` in register `0` and `w` in register `2`. -/
def wireOk : Expr := .lt (.size (.reg 2)) (.add (.reg 0) (.lit 1))

/-- `j < 2^(k + 1) − 1`, for `k` in register `0` and `j` in register `2`. -/
def partOk : Expr := .lt (.size (.add (.reg 2) (.lit 1))) (.add (.reg 0) (.lit 2))

/-- Run `core` on registers `0 … n − 1` if `g` holds, else output `0`. -/
def guard (g : Expr) (core : Prog) (n : ℕ) : Prog :=
  .ite g (.call core ((List.range n).map Expr.reg) 0) (.set 0 (.lit 0))

/-- On `[k, t, w]` with `w < 2^k`: `2^l + x` for `w`'s bag `(l, x)` if its rank is below
    `2 ⌊s / 2⌋`, else `0`. -/
def partCore : Prog :=
  .seq (.call seiferasLevelProg [.reg 0, .reg 1, .reg 2] 3)
  (.seq (.call seiferasIdxProg [.reg 0, .reg 1, .reg 2] 4)
  (.seq (.call seiferasRankProg [.reg 0, .reg 1, .reg 2] 5)
  (.seq (.call bagCardProg [.reg 0, .reg 1, .reg 3] 6)
  (.ite (.lt (.reg 5) (.mul (.lit 2) (.div (.reg 6) (.lit 2))))
    (.seq (.call pow2Prog [.reg 3] 7) (.set 0 (.add (.reg 7) (.reg 4))))
    (.set 0 (.lit 0))))))

def partP : Prog := guard wireOk partCore 3

def posP : Prog := guard wireOk seiferasRankProg 3

/-- On `[k, t, l, r]`: the `r`-th of `[m, a, b]` for a level-`l` bag (`selL`). -/
def lvlParam : Prog :=
  .seq (.call bagCardProg [.reg 0, .reg 1, .reg 2] 4)
  (.seq (.set 4 (.div (.reg 4) (.lit 2)))
  (.ite (.eq (.reg 3) (.lit 0)) (.set 0 (.reg 4))
    (.ite (.eq (.reg 3) (.lit 1)) (.call capNumProg [.reg 0, .reg 1, .reg 2] 0)
      (.seq (.call capDenProg [.reg 1, .reg 2] 5)
        (.set 0 (.mul (.mul (.lit 202) (.reg 5)) (.mul (.lit 2) (.reg 4))))))))

/-- On `[k, t, j, r]`: `lvlParam` at part `j`'s level. -/
def encCore : Prog := .call lvlParam [.reg 0, .reg 1, lvlE 2, .reg 3] 0

def encP : Prog := guard (.mul partOk (.lt (.reg 3) (.add (.lit 2) (.lit 1)))) encCore 4

/-- On `[k, t, j, a]`: the inverse oracle at part `j`'s bag `(l, j + 1 − 2^l)`. -/
def embCore : Prog :=
  .seq (.set 4 (lvlE 2))
  (.seq (.call pow2Prog [.reg 4] 5)
    (.call (invProg seiferasCard.prog seiferasFringe.prog)
      [.reg 0, .reg 1, .reg 4, .sub (.add (.reg 2) (.lit 1)) (.reg 5), .reg 3] 0))

def embP : Prog := guard (.mul partOk (.lt (.size (.reg 3)) (.add (.reg 0) (.lit 1)))) embCore 4

/-! **Values** -/

/-- A level's separator inputs `[m, a, b]`: `m = ⌊s / 2⌋`, `a / b = γₑ`. -/
def selL (k t l : ℕ) : SelIdx :=
  ⟨bagCard seiferasParams k t l / 2, capNum k t l,
    202 * capDen t l * (2 * (bagCard seiferasParams k t l / 2))⟩

theorem selOf_eq {k t j : ℕ} : selOf k t j = selL k t (bagOf k j).l := by
  unfold selOf selL half regsOf; rw [bagCard_eq_card]

theorem guard_eval {g : Expr} {core : Prog} {n : ℕ} (xs : List ℕ) (hn : xs.length = n) :
    (guard g core n).eval xs = if g.val (Store.ofList xs) ≠ 0 then core.eval xs else 0 := by
  have e : ((List.range n).map Expr.reg).map (·.val (Store.ofList xs)) = xs := by
    subst hn
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [Expr.val, Store.ofList, List.getElem?_eq_getElem h2]
  unfold guard Prog.eval
  rw [Prog.run_ite]
  split
  · simp [Prog.run_call', e]; rfl
  · simp [Prog.run_set, Expr.val]

theorem size_lt_iff {w k : ℕ} : w.size < k + 1 ↔ w < 2 ^ k := by
  rw [Nat.lt_succ_iff, Nat.size_le]

theorem lvlParam_eval (k t l r : ℕ) (hr : r < 3) :
    lvlParam.eval [k, t, l, r] = (selL k t l).enc.getD r 0 := by
  unfold Prog.eval
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
    simp [lvlParam, selL, SelIdx.enc, Prog.run_seq, Prog.run_call', Prog.run_ite,
      Prog.run_set, Expr.val, Store.ofList, bagCardProg_eval, capNumProg_eval, capDenProg_eval]

theorem encP_eval {k t j r : ℕ} (hj : j < count k) (hr : r < 3) :
    encP.eval [k, t, j, r] = (selOf k t j).enc.getD r 0 := by
  rw [encP, guard_eval (n := 4) [k, t, j, r] rfl]
  have hg : Expr.val (Store.ofList [k, t, j, r]) (.mul partOk (.lt (.reg 3) (.add (.lit 2) (.lit 1)))) ≠ 0 := by
    have := lt_count_iff.mp hj
    simp [partOk, Expr.val, Store.ofList, hr]; omega
  rw [ite_eq_left hg, selOf_eq, bagOf_l hj, ← lvlParam_eval _ _ _ _ hr]
  unfold Prog.eval
  simp [encCore, Prog.run_call', lvlE, Expr.val, Store.ofList, lvlOf]
  rfl

/-- Wherever the oracle is right, it gives each wire's bag and rank, and `locate` agrees. -/
theorem locate_of_place {k t : ℕ} (hP : PlaceCorrect seiferasParams k t) (w : Fin (2 ^ k)) :
    ∃ b : Bag k, w ∈ (pl k t).regs b ∧
      placeSpec seiferasParams k t w = (b.l, b.x, rank ((pl k t).regs b) w) ∧
      (locate k t w).map (fun x ↦ (x.1, x.2.val)) =
        if rank ((pl k t).regs b) w < 2 * (((pl k t).regs b).card / 2) then
          some (bagIdx b, rank ((pl k t).regs b) w) else none := by
  obtain ⟨b, hw, hs⟩ := hP w
  refine ⟨b, hw, hs, ?_⟩
  have hreg : regsOf k t (bagIdx b) = (pl k t).regs b := by unfold regsOf; rw [bagOf_bagIdx]
  have hw' : w ∈ regsOf k t (bagIdx b) := by rw [hreg]; exact hw
  rw [locate_eq (bagIdx_lt b) hw']
  by_cases hr : rank (regsOf k t (bagIdx b)) w < 2 * half k t (bagIdx b)
  · rw [dite_eq_left hr]
    have hr' := hr
    simp only [half, hreg] at hr'
    rw [ite_eq_left hr']
    simp [hreg]
  · rw [dite_eq_right hr]
    have hr' := hr
    simp only [half, hreg] at hr'
    rw [ite_eq_right hr']
    rfl

theorem partCore_eval (k t w : ℕ) :
    partCore.eval [k, t, w] =
      if (placeSpec seiferasParams k t w).2.2 <
          2 * (bagCard seiferasParams k t (placeSpec seiferasParams k t w).1 / 2) then
        2 ^ (placeSpec seiferasParams k t w).1 + (placeSpec seiferasParams k t w).2.1 else 0 := by
  have e1 : seiferasLevelProg.eval [k, t, w] = (placeSpec seiferasParams k t w).1 :=
    placeLevelProg_eval seiferasCard seiferasFringe k t w
  have e2 : seiferasIdxProg.eval [k, t, w] = (placeSpec seiferasParams k t w).2.1 :=
    placeIdxProg_eval seiferasCard seiferasFringe k t w
  have e3 : seiferasRankProg.eval [k, t, w] = (placeSpec seiferasParams k t w).2.2 :=
    placeRankProg_eval seiferasCard seiferasFringe k t w
  unfold Prog.eval
  simp only [partCore, Prog.run_seq, Prog.run_call', Prog.run_ite, Prog.run_set]
  simp [Expr.val, Store.ofList, e1, e2, e3, bagCardProg_eval]
  split <;> simp [Function.update, pow2Prog_eval]

theorem partP_eval {k t : ℕ} (hP : PlaceCorrect seiferasParams k t) (w : Fin (2 ^ k)) :
    partP.eval [k, t, w.val] =
      match locate k t w with
      | none => 0
      | some x => x.1 + 1 := by
  obtain ⟨b, hw, hs, hl⟩ := locate_of_place hP w
  rw [partP, guard_eval (n := 3) [k, t, w.val] rfl, ite_eq_left (by simp [wireOk, Expr.val, Store.ofList]; exact Nat.size_le.mpr w.isLt),
    partCore_eval, hs, ← bagCard_eq_card]
  dsimp only
  cases h : locate k t w with
  | none =>
    rw [h] at hl
    split_ifs at hl with hr
    · simp at hl
    · rw [ite_eq_right hr]
  | some x =>
    rw [h] at hl
    split_ifs at hl with hr
    · rw [ite_eq_left hr]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
      show 2 ^ b.l + b.x = x.1 + 1
      rw [hl.1, bagIdx_succ]
    · simp at hl

theorem posP_eval {k t : ℕ} (hP : PlaceCorrect seiferasParams k t) (w : Fin (2 ^ k))
    (x : Σ j, Fin (2 * half k t j)) (hx : locate k t w = some x) :
    posP.eval [k, t, w.val] = x.2.val := by
  obtain ⟨b, hw, hs, hl⟩ := locate_of_place hP w
  rw [posP, guard_eval (n := 3) [k, t, w.val] rfl, ite_eq_left (by simp [wireOk, Expr.val, Store.ofList]; exact Nat.size_le.mpr w.isLt)]
  rw [hx] at hl
  split_ifs at hl
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
    rw [hl.2, seiferasRankProg, placeRankProg_eval seiferasCard seiferasFringe, hs]
  · simp at hl

theorem embCore_eval (k t j a : ℕ) :
    embCore.eval [k, t, j, a] = invSpec seiferasParams k t (lvlOf j) (idxOf j) a := by
  rw [← invProg_eval seiferasCard seiferasFringe]
  unfold Prog.eval
  simp [embCore, Prog.run_seq, Prog.run_call', Prog.run_set, lvlE, Expr.val,
    Store.ofList, pow2Prog_eval, lvlOf, idxOf]
  rfl

theorem embP_eval {k t : ℕ} (hP : PlaceCorrect seiferasParams k t) {j : ℕ} (hj : j < count k)
    (a : Fin (2 * half k t j)) :
    embP.eval [k, t, j, a.val] = (sepEmb (regsOf k t j) a).val := by
  have ha : a.val < 2 ^ k := by
    have h1 := a.isLt
    have h2 : (regsOf k t j).card ≤ 2 ^ k := (card_le_univ _).trans_eq (by simp)
    simp only [half] at h1; omega
  rw [embP, guard_eval (n := 4) [k, t, j, a.val] rfl, ite_eq_left (by
    have := lt_count_iff.mp hj
    have := a.isLt
    have := Nat.size_le.mpr ha
    simp [partOk, Expr.val, Store.ofList]; omega), embCore_eval]
  set w := sepEmb (regsOf k t j) a
  obtain ⟨b, hw, hs⟩ := hP w
  have hb : b = bagOf k j := by
    by_contra hne
    exact disjoint_left.mp ((pl k t).disjoint _ _ hne) hw (sepEmb_mem _ a)
  subst hb
  have h := invSpec_placeSpec (p := seiferasParams) (k := k) t w.val
  rw [hs] at h
  dsimp only at h
  have hr : (((pl k t).regs (bagOf k j)).filter (· < w)).card = a.val := rank_sepEmb _ a
  rw [bagOf_l hj, bagOf_x hj, hr] at h
  exact h

end BagStage

end Uniform

end
