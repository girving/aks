module
/-
  # The Finishing Sort at `seiferasParams`, Unconditionally

  `finishLayered_equiv_seiferas'`: `finishLayered_equiv_seiferas` with its hypothesis
  `FinishTiles` discharged by `finishTiles_seiferas`, for `k ≥ 10`.
-/

public import AKS.Uniform.FinishEquiv
public import AKS.Uniform.BagPlaceTiles

@[expose] public section

namespace Uniform

theorem finishLayered_equiv_seiferas' {k : ℕ} (hk : 10 ≤ k) :
    NetEquiv (finishLayered k).net
      (finishAt seiferasParams (stages seiferasParams k (numStages seiferasParams k)).value).net :=
  finishLayered_equiv_seiferas (by omega) (BagPlace.finishTiles_seiferas hk)

end Uniform

end
