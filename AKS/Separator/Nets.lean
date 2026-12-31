module
/-
  # Separator Families for the Bag Tree

  `SepNets γ ε`: what the bag tree needs from its separators. A bag with effective fraction
  `γₑ ≥ γ` gets a network on its `2 m` wires that is a `(γₑ, ε)`-separator and an `ε`-halver, with
  uniformly bounded depth and size.

  Key results:
  - `SepNets`
  - `chainNets`: the chain of halvers (`separatorNet`)
-/

public import AKS.Separator.SepProof
public import AKS.Separator.Size

@[expose] public section

/-- Separators for every effective fraction `γₑ` and every even size. -/
structure SepNets (γ ε : ℚ) where
  /-- The separator for fraction `γₑ` on `2 m` wires. -/
  net : ℚ → (m : ℕ) → ComparatorNetwork (2 * m)
  /-- Depth bound for `γₑ ≥ γ`. -/
  depth : ℕ
  /-- Size bound per wire pair for `γₑ ≥ γ`. -/
  sizeFactor : ℕ
  isSep : ∀ γₑ : ℚ, γₑ ≤ 1 / 2 → ∀ m, IsSeparator (net γₑ m) ↑γₑ ↑ε
  /-- Every separator also separates at `1/2`. -/
  isHalf : ∀ γₑ m, IsSeparator (net γₑ m) (1 / 2) ↑ε
  depth_le : ∀ γₑ : ℚ, γ ≤ γₑ → ∀ m, (net γₑ m).depth ≤ depth
  size_le : ∀ γₑ : ℚ, γ ≤ γₑ → ∀ m, (net γₑ m).size ≤ m * sizeFactor

/-- The chain of halvers: a full halver, then `sepLevels γ` levels of prefix and suffix
    halvers (`AKS/Separator/General.lean`). -/
def chainNets (γ ε : ℚ) (hγ : 0 < γ) (hε : 0 < ε) : SepNets γ ε where
  net γₑ m := separatorNet γₑ ε (sepLevels γ) hε m
  depth := separatorDepth γ ε (sepLevels γ) hε
  sizeFactor := separatorSizeFactor γ ε (sepLevels γ) hε
  isSep γₑ h m := separatorNet_isSeparator γₑ ε (sepLevels γ) hε h m
  isHalf γₑ m := halver_isSeparator_half _ _ (by exact_mod_cast hε.le)
    (separatorNet_isHalver γₑ ε (sepLevels γ) hε m)
  depth_le _ h m := separatorNet_depth_le hε h (one_lt_pow_sepLevels hγ) m
  size_le _ h m := separatorNet_size_le hε h (one_lt_pow_sepLevels hγ) m

end
