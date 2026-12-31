module
/-
  # The Bag Placement Oracle: Programs and Their Values

  Programs for the spec of `BagPlace.lean`, given programs for the tables they read:
  `CardProg p` computes `bagCard p k t l` on `[k, t, l]` and `FringeProg p` computes
  `fringe p k t l s` on `[k, t, l, s]`, each at cost `c (k + 1)^d` (the shapes of
  `bagCardProg_eval`, `bagCardProg_cost_poly`, `fringeProg_eval`, `fringeProg_cost_poly` for
  `seiferasParams`). From programs `C`, `F`:

  - `cardGProg C`, `fProg`, `hProg`, `topProg` on `[k, u, l]`: `bagCard` (`0` above level `k`),
    `bagF`, `bagH`, `bagTop`; `mProg` on `[k, t, l]`: `bagM`.
  - `aProg` on `[k, t, l, x]`: `bagA`, down the ancestors of `(l, x)` from the root, `l` passes.
  - `nProg` on `[k, t, l]`: `bagN`, up from level `k`, `k + 1 - l` passes.
  - `placeCore` on `[k, t, w]`: the descent, `k + 1` passes of `placeBody` (`descStep`), and
    `placeLevelProg`, `placeIdxProg`, `placeRankProg` its three outputs (`placeSpec`).

  Value proofs: `BagPlaceValue.lean`, `BagPlaceDesc.lean`. Costs: `BagPlaceCost.lean` … `BagPlaceCost6.lean`.
-/

public import AKS.Uniform.BagPlace
public import AKS.Uniform.Prog

@[expose] public section

namespace Uniform

namespace BagPlace

/-- A program for `bagCard p` on inputs `[k, t, l]`, at cost `c (k + 1)^d` for `t ≤ 3k + 3`,
    `l ≤ k`. -/
structure CardProg (p : Params) where
  prog : Prog
  c : ℕ
  d : ℕ
  eval_eq : ∀ k t l, prog.eval [k, t, l] = bagCard p k t l
  cost_le : ∀ {k t l}, t ≤ 3 * k + 3 → l ≤ k → prog.cost [k, t, l] ≤ c * (k + 1) ^ d

/-- A program for `fringe p` on inputs `[k, t, l, s]`, at cost `c (k + 1)^d` for `t ≤ 3k + 3`,
    `l ≤ k + 1`, `s ≤ 2^k`. -/
structure FringeProg (p : Params) where
  prog : Prog
  c : ℕ
  d : ℕ
  eval_eq : ∀ k t l s, prog.eval [k, t, l, s] = fringe p k t l s
  cost_le : ∀ {k t l s}, t ≤ 3 * k + 3 → l ≤ k + 1 → s ≤ 2 ^ k →
    prog.cost [k, t, l, s] ≤ c * (k + 1) ^ d

/-! **Loops as invariants** -/

theorem iter_inv (body : Store → Store × ℕ) (P : ℕ → Store → Prop) (n : ℕ)
    (h : ∀ j < n, ∀ s, P j s → P (j + 1) (body s).1) (s : Store) (hs : P 0 s) :
    ∀ m ≤ n, P m (Prog.iter body m s).1
  | 0, _ => hs
  | m + 1, hm => h m (by omega) _ (iter_inv body P n h s hs m (by omega))

theorem loop_inv (e : Expr) (body : Prog) (P : ℕ → Store → Prop) (s : Store)
    (h : ∀ j < e.val s, ∀ s', P j s' → P (j + 1) (body.run s').1) (hs : P 0 s) :
    P (e.val s) ((Prog.loop e body).run s).1 := by
  rw [Prog.run_loop]
  exact iter_inv body.run P _ h s hs _ le_rfl

/-! **Programs** -/

/-- Registers `0, 1, 2` as arguments. -/
def args3 : List Expr := [.reg 0, .reg 1, .reg 2]

/-- `bagCard` on `[k, u, l]`, `0` above level `k` without calling `C`. -/
def cardGProg (C : Prog) : Prog :=
  .ite (.lt (.reg 0) (.reg 2)) (.set 0 (.lit 0)) (.call C args3 0)

/-- On `[k, u, l]`: register `3` the size, `4` the fringe of a level-`l` bag in stage `u`. -/
def cfProg (C F : Prog) : Prog :=
  .seq (.call (cardGProg C) args3 3) (.call F [.reg 0, .reg 1, .reg 2, .reg 3] 4)

/-- `bagH` from registers `3, 4`. -/
def hE : Expr := .sub (.div (.reg 3) (.lit 2)) (.reg 4)

def fProg (C F : Prog) : Prog := .seq (cfProg C F) (.set 0 (.reg 4))

def hProg (C F : Prog) : Prog := .seq (cfProg C F) (.set 0 hE)

def topProg (C F : Prog) : Prog :=
  .seq (cfProg C F) (.set 0 (.sub (.sub (.reg 3) (.reg 4)) (.mul (.lit 2) hE)))

/-- Arguments `[k, t - 1, l + 1]`. -/
def mArgs : List Expr := [.reg 0, .sub (.reg 1) (.lit 1), .add (.reg 2) (.lit 1)]

/-- `bagM` on `[k, t, l]`. -/
def mProg (C F : Prog) : Prog :=
  .seq (.call (topProg C F) mArgs 3) (.seq (.call (fProg C F) mArgs 4) (.set 0 (.add (.reg 3) (.reg 4))))

/-- The stage `t - (l - j)` of the ancestor at level `j`. -/
def vE : Expr := .sub (.reg 1) (.sub (.reg 2) (.reg 4))

/-- `aStep v j b a` from inputs `3 = b`, `4 = a` and registers `5 = M`, `6 = F`, `7 = H`,
    `8 = F` two levels down. -/
def aE : Expr :=
  .add (.sub (.add (.reg 4) (.mul (.reg 3) (.reg 5))) (.add (.reg 6) (.mul (.reg 3) (.reg 7)))) (.reg 8)

/-- `aStep` on `[k, v, j, b, a]`. -/
def stepProg (C F : Prog) : Prog :=
  .seq (.call (mProg C F) args3 5)
  (.seq (.call (fProg C F) args3 6)
  (.seq (.call (hProg C F) args3 7)
  (.seq (.call (fProg C F) [.reg 0, .reg 1, .add (.reg 2) (.lit 2)] 8)
  (.set 0 aE))))

/-- One pass down the ancestors: registers `4 = j`, `5 = 2^(l - j)`, `6 = A` of the ancestor at
    level `j`, `7` the next bit of `x`. -/
def aBody (C F : Prog) : Prog :=
  .seq (.set 5 (.div (.reg 5) (.lit 2)))
  (.seq (.set 7 (.mod (.div (.reg 3) (.reg 5)) (.lit 2)))
  (.seq (.call (stepProg C F) [.reg 0, vE, .reg 4, .reg 7, .reg 6] 6)
    (.set 4 (.add (.reg 4) (.lit 1)))))

/-- Doubling register `5`. -/
def dblBody : Prog := .set 5 (.add (.reg 5) (.reg 5))

/-- `bagA` on `[k, t, l, x]`. -/
def aProg (C F : Prog) : Prog :=
  .seq (.set 5 (.lit 1))
  (.seq (.loop (.reg 2) dblBody)
  (.seq (.call (fProg C F) [.reg 0, .sub (.sub (.reg 1) (.reg 2)) (.lit 1), .lit 1] 6)
  (.seq (.loop (.reg 2) (aBody C F)) (.set 0 (.reg 6)))))

/-- One pass up the levels: register `3 = j`, `4 = bagN t (j + 1)`. -/
def nBody (C : Prog) : Prog :=
  .seq (.call C [.reg 0, .reg 1, .reg 3] 5)
  (.seq (.set 4 (.add (.reg 5) (.mul (.lit 2) (.reg 4)))) (.set 3 (.sub (.reg 3) (.lit 1))))

/-- `bagN` on `[k, t, l]`. -/
def nProg (C : Prog) : Prog :=
  .seq (.set 3 (.reg 0))
  (.seq (.loop (.sub (.add (.reg 0) (.lit 1)) (.reg 2)) (nBody C)) (.set 0 (.reg 4)))

/-- Registers `8 = own`, `9 = a`, `10 = m` of the bag `(cl, cx)` = registers `3, 4`. -/
def ownProg (C F : Prog) : Prog :=
  .seq (.call (cardGProg C) [.reg 0, .reg 1, .reg 3] 8)
  (.ite (.eq (.reg 8) (.lit 0)) (.seq (.set 9 (.lit 0)) (.set 10 (.lit 0)))
    (.seq (.call (aProg C F) [.reg 0, .reg 1, .reg 3, .reg 4] 9)
      (.call (mProg C F) [.reg 0, .reg 1, .reg 3] 10)))

def leftP : Prog :=
  .seq (.set 3 (.add (.reg 3) (.lit 1)))
  (.seq (.set 4 (.mul (.lit 2) (.reg 4))) (.set 5 (.add (.reg 5) (.reg 9))))

def midP : Prog := .seq (.set 5 (.add (.reg 5) (.reg 7))) (.set 6 (.lit 1))

def rightP : Prog :=
  .seq (.set 3 (.add (.reg 3) (.lit 1)))
  (.seq (.set 4 (.add (.mul (.lit 2) (.reg 4)) (.lit 1)))
    (.set 5 (.add (.reg 5) (.add (.add (.reg 9) (.reg 7)) (.reg 10)))))

def topP : Prog := .seq (.set 5 (.add (.reg 5) (.mul (.lit 2) (.reg 7)))) (.set 6 (.lit 1))

/-- The five ranges of `r = w - st` (register `11`). -/
def moveP : Prog :=
  .seq (.set 11 (.sub (.reg 2) (.reg 5)))
  (.ite (.lt (.reg 11) (.reg 9)) (.set 6 (.lit 1))
  (.ite (.lt (.reg 11) (.add (.reg 9) (.reg 7))) leftP
  (.ite (.lt (.reg 11) (.add (.add (.reg 9) (.reg 7)) (.reg 10))) midP
  (.ite (.lt (.reg 11) (.add (.add (.reg 9) (.mul (.lit 2) (.reg 7))) (.reg 10))) rightP topP))))

/-- One step of the descent on `[k, t, w]`: registers `3 = cl`, `4 = cx`, `5 = st`,
    `6 = done`, `7 = L`. -/
def placeBody (C F : Prog) : Prog :=
  .ite (.reg 6) .skip
    (.seq (.call (nProg C) [.reg 0, .reg 1, .add (.reg 3) (.lit 1)] 7)
      (.ite (.eq (.reg 7) (.lit 0)) (.set 6 (.lit 1)) (.seq (ownProg C F) moveP)))

/-- The descent: `k + 1` steps. -/
def placeCore (C F : Prog) : Prog := .loop (.add (.reg 0) (.lit 1)) (placeBody C F)

def placeLevelProg (C F : Prog) : Prog := .seq (placeCore C F) (.set 0 (.reg 3))

def placeIdxProg (C F : Prog) : Prog := .seq (placeCore C F) (.set 0 (.reg 4))

def placeRankProg (C F : Prog) : Prog := .seq (placeCore C F) (.set 0 (.sub (.reg 2) (.reg 5)))

end BagPlace

end Uniform

end
