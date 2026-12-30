module
/-
  # Seiferas Network Size

  A sharper count of comparators than `size ≤ n · depth / 2`. Each bag's separator has at most
  `5 (C / 2) d` comparators on its `C` wires (`separatorNet_size_le`), where `d = p.halverDepth`,
  and the bags of a stage are disjoint, so a stage has at most `5 d 2^k / 2` comparators, against
  `stageDepth p · 2^k / 2` from depth. The finish step adds at most `9 · 2^k / 2`.

  - `stage_size_le`: `2 · size ≤ 5 d 2^k` for one stage
  - `seiferasNetwork_size_le`: `2 · size ≤ ⌈5 d · sa / sb⌉ · k · 2^k`
-/

public import AKS.Bags.Depth
public import AKS.Separator.Size

@[expose] public section

open Finset

/-- The depth of the halvers in the separators of a stage, at the smallest fraction `γ`. -/
def Params.halverDepth (p : Params) : ℕ := sepHalverDepth p.γ p.ε p.hε_pos

/-- Each bag's separator has at most `5 (C / 2) d` comparators. -/
theorem built_size_le (p : Params) (k : ℕ) (hk : 10 ≤ k) (t : ℕ) (ht : t ≤ numStages p k)
    (b : Bag k) :
    let pl := (stages p k t).value
    let regs := pl.regs b
    let γₑ := effectiveGamma p.γ (capacity p k t b.l) (2 * (regs.card / 2))
    let hγₑ := effectiveGamma_pos p.hγ_pos (capacity_pos p k t b.l) _
    (separateAndSplit γₑ p.ε hγₑ p.hε_pos regs (fringe p k t b.l regs.card)).net.size ≤
      5 * (regs.card / 2) * p.halverDepth := by
  intro pl regs γₑ hγₑ
  show (⟨((separatorNet γₑ p.ε hγₑ p.hε_pos (regs.card / 2)).scatterEmbed
    (2 ^ k) _).comparators ++ []⟩ : ComparatorNetwork (2 ^ k)).size ≤ _
  simp only [ComparatorNetwork.size, List.append_nil]
  rw [← ComparatorNetwork.size, ComparatorNetwork.scatterEmbed_size]
  refine (separatorNet_size_le _ _ _ _ _).trans (Nat.mul_le_mul_left _ ?_)
  exact sepHalverDepth_antitone p.hγ_pos (effectiveGamma_ge_gamma p.γ _ p.hγ_pos _
    (bag_wire_count_le_capacity p k hk t ht b)) p.hε_pos

/-- The registers of all bags number at most `2^k`. -/
theorem sum_regs_card_le {k : ℕ} (pl : Placement k) :
    ∑ b ∈ (allBags k).toFinset, (pl.regs b).card ≤ 2 ^ k := by
  rw [← card_biUnion (fun a _ b _ hab ↦ pl.disjoint a b hab)]
  exact (card_le_card (subset_univ _)).trans (by simp)

/-- One stage has at most `5 d 2^k / 2` comparators. -/
theorem stage_size_le (p : Params) (k : ℕ) (hk : 10 ≤ k) (t : ℕ) (ht : t ≤ numStages p k) :
    2 * (stage p (stages p k t).value t).net.size ≤ 5 * p.halverDepth * 2 ^ k := by
  set pl := (stages p k t).value
  let built : Bag k → Build (2 ^ k) (BagSplit k) := fun b ↦
    let regs := pl.regs b
    let γₑ := effectiveGamma p.γ (capacity p k t b.l) (2 * (regs.card / 2))
    separateAndSplit γₑ p.ε (effectiveGamma_pos p.hγ_pos (capacity_pos p k t b.l) _) p.hε_pos
      regs (fringe p k t b.l regs.card)
  have e : (stage p pl t).net.size =
      ∑ b ∈ (allBags k).toFinset, (built b).net.size := by
    show (((allBags k).flatMap fun b ↦ (built b).net.comparators) ++ []).length = _
    rw [List.append_nil, List.length_flatMap, List.sum_toFinset _ allBags_nodup]
    rfl
  rw [e, mul_sum]
  calc ∑ b ∈ (allBags k).toFinset, 2 * (built b).net.size
      ≤ ∑ b ∈ (allBags k).toFinset, 5 * p.halverDepth * (pl.regs b).card := by
        refine sum_le_sum fun b _ ↦ ?_
        have h := built_size_le p k hk t ht b
        have h2 := Nat.mul_div_le (pl.regs b).card 2
        calc 2 * (built b).net.size ≤ 2 * (5 * ((pl.regs b).card / 2) * p.halverDepth) :=
              Nat.mul_le_mul_left 2 h
          _ = 5 * p.halverDepth * (2 * ((pl.regs b).card / 2)) := by ring
          _ ≤ 5 * p.halverDepth * (pl.regs b).card := Nat.mul_le_mul_left _ (by omega)
    _ = 5 * p.halverDepth * ∑ b ∈ (allBags k).toFinset, (pl.regs b).card := (mul_sum ..).symm
    _ ≤ 5 * p.halverDepth * 2 ^ k := Nat.mul_le_mul_left _ (sum_regs_card_le pl)

theorem stages_size_le (p : Params) (k : ℕ) (hk : 10 ≤ k) (t : ℕ) (ht : t ≤ numStages p k) :
    2 * (stages p k t).net.size ≤ t * (5 * p.halverDepth * 2 ^ k) := by
  induction t with
  | zero => simp [stages, ComparatorNetwork.size]
  | succ t ih =>
    have h := stage_size_le p k hk t (by omega)
    have ih := ih (by omega)
    show 2 * ((stages p k t).net.comparators ++
      (stage p (stages p k t).value t).net.comparators).length ≤ _
    rw [List.length_append]
    simp only [ComparatorNetwork.size] at h ih
    nlinarith

/-- The finish step has at most `9 · 2^k / 2` comparators. -/
theorem finishAt_size_le (p : Params) (k : ℕ) :
    2 * (finishAt p (stages p k (numStages p k)).value).net.size ≤ 6 * 2 ^ k := by
  set pl := (stages p k (numStages p k)).value
  set fl := k - 3
  set bags := bagsAt k fl (by omega)
  let mkNet := fun b ↦
    let regs := subregs pl b
    (bitonicNetwork regs.card).scatterEmbed (2 ^ k) (regs.orderEmbOfFin rfl)
  have e : (finishAt p pl).net.size = ∑ b ∈ bags.toFinset, (mkNet b).size := by
    show ((bags.map fun b ↦ mkNet b).flatMap ComparatorNetwork.comparators).length = _
    rw [List.flatMap_map, List.length_flatMap, List.sum_toFinset _ (bagsAt_nodup (by omega))]
    rfl
  have hdisj : ∀ a ∈ bags.toFinset, ∀ b ∈ bags.toFinset, a ≠ b →
      Disjoint (subregs pl a) (subregs pl b) := fun a ha b hb hab ↦
    subregs_disjoint pl a b hab
      (by rw [bagsAt_level (List.mem_toFinset.mp ha), bagsAt_level (List.mem_toFinset.mp hb)])
  rw [e, mul_sum]
  calc ∑ b ∈ bags.toFinset, 2 * (mkNet b).size
      ≤ ∑ b ∈ bags.toFinset, 6 * (subregs pl b).card := by
        refine sum_le_sum fun b hb ↦ ?_
        have hbl : b.l = fl := bagsAt_level (List.mem_toFinset.mp hb)
        have hsize : b.size ≤ 8 := by
          unfold Bag.size; rw [hbl]; exact bagSize_finishLevel_le k
        have hd := bitonicNetwork_depth_le_six _
          ((subregs_card_le_bagSize p k (numStages p k) b).trans hsize)
        have hs := size_le_half_n_mul_depth (bitonicNetwork (subregs pl b).card)
        rw [show (mkNet b).size = (bitonicNetwork (subregs pl b).card).size from
          ComparatorNetwork.scatterEmbed_size _ _ _]
        nlinarith
    _ = 6 * ∑ b ∈ bags.toFinset, (subregs pl b).card := (mul_sum ..).symm
    _ ≤ 6 * 2 ^ k := by
        rw [← card_biUnion hdisj]
        exact Nat.mul_le_mul_left _ ((card_le_card (subset_univ _)).trans (by simp))

/-- Size constant `⌈5 d · sa / sb⌉`, with `d` the halver depth. -/
def Params.sizeConst (p : Params) : ℕ := (5 * p.halverDepth * p.sa + p.sb - 1) / p.sb

/-- **Size of the Seiferas network:** `2 · size ≤ ⌈5 d · sa / sb⌉ · k · 2^k`. -/
theorem seiferasNetwork_size_le (p : Params) (k : ℕ) (hk : 10 ≤ k) (hd : 2 ≤ p.halverDepth) :
    2 * (seiferasNetwork p k).size ≤ p.sizeConst * k * 2 ^ k := by
  have h1 := stages_size_le p k hk (numStages p k) le_rfl
  have h2 := finishAt_size_le p k
  have hT := numStages_add_two_le_ceil p k (by omega)
  have ⟨_, hc⟩ := p.stagesCeil_spec k
  have hb := p.hsb
  set d := p.halverDepth
  have hD : 5 * d * p.sa ≤ p.sb * p.sizeConst := le_mul_ceilDiv _ _ hb
  have hsize : 2 * (seiferasNetwork p k).size ≤ (numStages p k * (5 * d) + 6) * 2 ^ k := by
    show 2 * ((stages p k (numStages p k)).net.comparators ++
      (finishAt p (stages p k (numStages p k)).value).net.comparators).length ≤ _
    rw [List.length_append]
    simp only [ComparatorNetwork.size] at h1 h2
    have : numStages p k * (5 * d * 2 ^ k) = numStages p k * (5 * d) * 2 ^ k := by ring
    nlinarith
  refine hsize.trans (Nat.mul_le_mul_right _ ?_)
  -- `sb (T · 5d + 6) ≤ 5d (sa k − sb − 1) + 6 sb ≤ 5d · sa · k ≤ sb · sizeConst · k`
  have key : p.sb * (numStages p k * (5 * d) + 6) ≤ p.sb * (p.sizeConst * k) := by
    set T := numStages p k
    have h1 : p.sb * (T + 2) * (5 * d) ≤ (p.sa * k + p.sb - 1) * (5 * d) :=
      Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hT).trans hc)
    have h3 : 5 * d * p.sa * k ≤ p.sb * p.sizeConst * k := Nat.mul_le_mul_right k hD
    have h4 : p.sa * k + p.sb - 1 + 1 = p.sa * k + p.sb := by omega
    nlinarith
  exact Nat.le_of_mul_le_mul_left key hb

theorem seiferasParams_halverDepth : seiferasParams.halverDepth = 789 := by decide +kernel

end
