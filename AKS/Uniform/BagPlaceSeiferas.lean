module
/-
  # The Bag Placement Oracle at `seiferasParams`

  `seiferasCard` and `seiferasFringe` wrap `bagCardProg` and `fringeProg` as the inputs
  `CardProg` and `FringeProg` of the placement oracle, so `placeLevelProg`, `placeIdxProg` and
  `placeRankProg` cost at most `2048 (2 · 10^16 + 10^8) (k + 1)^15` on `[k, t, w]`.
-/

public import AKS.Uniform.BagPlaceCost6
public import AKS.Uniform.BagCardCost2

@[expose] public section

namespace Uniform

namespace BagPlace

/-- `bagCardProg` as the oracle's bag size program. -/
def seiferasCard : CardProg seiferasParams where
  prog := bagCardProg
  c := 10 ^ 16
  d := 8
  eval_eq := bagCardProg_eval
  cost_le := bagCardProg_cost_poly

/-- `fringeProg` as the oracle's fringe program. -/
def seiferasFringe : FringeProg seiferasParams where
  prog := fringeProg
  c := 2 * 10 ^ 13
  d := 3
  eval_eq := fringeProg_eval
  cost_le := fringeProg_cost_poly

/-- The oracle at `seiferasParams`: the level of wire `w`'s bag after `t` stages. -/
def seiferasLevelProg : Prog := placeLevelProg seiferasCard.prog seiferasFringe.prog

/-- The oracle at `seiferasParams`: the index of wire `w`'s bag after `t` stages. -/
def seiferasIdxProg : Prog := placeIdxProg seiferasCard.prog seiferasFringe.prog

/-- The oracle at `seiferasParams`: wire `w`'s rank in its bag after `t` stages. -/
def seiferasRankProg : Prog := placeRankProg seiferasCard.prog seiferasFringe.prog

/-- The common cost bound of the three outputs. -/
def seiferasPlaceC : ℕ := 2048 * (10 ^ 16 + 2 * 10 ^ 13 + 10 ^ 8)

theorem seiferasLevelProg_cost {k t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) :
    seiferasLevelProg.cost [k, t, w] ≤ seiferasPlaceC * (k + 1) ^ 15 :=
  placeLevelProg_cost seiferasParams_A_le seiferasCard seiferasFringe ht hw

theorem seiferasIdxProg_cost {k t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) :
    seiferasIdxProg.cost [k, t, w] ≤ seiferasPlaceC * (k + 1) ^ 15 :=
  placeIdxProg_cost seiferasParams_A_le seiferasCard seiferasFringe ht hw

theorem seiferasRankProg_cost {k t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) :
    seiferasRankProg.cost [k, t, w] ≤ seiferasPlaceC * (k + 1) ^ 15 :=
  placeRankProg_cost seiferasParams_A_le seiferasCard seiferasFringe ht hw

end BagPlace

end Uniform

end
