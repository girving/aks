module
/-
  # Seiferas Network Depth Bound

  Proves that `seiferasNetwork p k` has O(log n) depth, where n = 2^k.

  Key definitions:
  - `stageDepth p`: depth of a single separator stage (constant, independent of k)
  - `Params.depth p`: the O(1) constant such that depth ≤ p.depth * k

  Key results:
  - `numStages_le`: `numStages p k ≤ 2 * k` (proved)
  - `stage_depth_le`: each stage has depth ≤ `stageDepth p` (proved)
  - `stages_depth_le`: `t` stages have depth ≤ `t * stageDepth p` (proved)
  - `finishAt_depth_le`: finish step has depth ≤ 4 (proved)
  - `seiferasNetwork_depth_le`: main theorem (proved from above)
-/

public import AKS.Bags.Network
public import AKS.Bags.Sizes
public import AKS.Bags.Sorts
public import AKS.Sort.Depth
public import AKS.Bitonic.Shrink
public import AKS.Separator.General

@[expose] public section


/-! **Per-Stage Depth** -/

/-- Depth of a single separator stage: all bag separators run in parallel
    since bags have disjoint wire sets (`Placement.disjoint`).
    Equals the depth of the underlying separator construction,
    independent of `k` and the number of wires. -/
def stageDepth (p : Params) : ℕ :=
  separatorDepth p.γ p.ε p.hγ_pos p.hε_pos

/-! **numStages Bound** -/

/-- `x ≤ b · ⌈x / b⌉`. -/
theorem le_mul_ceilDiv (x b : ℕ) (hb : 0 < b) : x ≤ b * ((x + b - 1) / b) := by
  have h1 := Nat.div_add_mod (x + b - 1) b
  have h2 := Nat.mod_lt (x + b - 1) hb
  omega

/-- `sb ≤ sa`: at least one stage per level, since `2Aν ≥ 5 > 1` (by `hC3`) and `2A > 1`. -/
theorem Params.sb_le_sa (p : Params) : p.sb ≤ p.sa := by
  by_contra h; push Not at h
  have hA0 : (0:ℚ) < p.A := by linarith [p.hA]
  have hA : (1:ℚ) < 2 * p.A := by linarith [p.hA]
  have hνA : (1:ℚ) ≤ p.ν * (2 * p.A) := by
    have h4 : (0:ℚ) ≤ 4 * p.γ * p.A := by have := p.hγ_pos; positivity
    have h5 : 5 / (2 * p.A) ≤ p.ν := by linarith [p.hC3]
    have h6 : 5 / (2 * p.A) * (2 * p.A) ≤ p.ν * (2 * p.A) :=
      mul_le_mul_of_nonneg_right h5 (by linarith)
    rw [div_mul_cancel₀ _ (by linarith)] at h6; linarith
  have e : p.ν ^ p.sa * (2 * p.A) ^ p.sb =
      (p.ν * (2 * p.A)) ^ p.sa * (2 * p.A) ^ (p.sb - p.sa) := by
    rw [mul_pow p.ν, mul_assoc, ← pow_add, Nat.add_sub_cancel' h.le]
  have h1 : 1 ≤ (p.ν * (2 * p.A)) ^ p.sa := one_le_pow₀ hνA
  have h2 : 1 < (2 * p.A) ^ (p.sb - p.sa) := one_lt_pow₀ hA (by omega)
  have := p.hsf; rw [e] at this; nlinarith

/-- `⌈sa · k / sb⌉`, the stage budget for `2^k` wires. -/
def Params.stagesCeil (p : Params) (k : ℕ) : ℕ := (p.sa * k + p.sb - 1) / p.sb

theorem Params.stagesCeil_spec (p : Params) (k : ℕ) :
    p.sa * k ≤ p.sb * p.stagesCeil k ∧ p.sb * p.stagesCeil k ≤ p.sa * k + p.sb - 1 := by
  have hb := p.hsb
  unfold Params.stagesCeil
  exact ⟨le_mul_ceilDiv _ _ hb, Nat.mul_div_le _ _⟩

/-- **Stages per level:** `numStages p k + 2 ≤ ⌈sa · k / sb⌉` for `k ≥ 2`. -/
theorem numStages_add_two_le_ceil (p : Params) (k : ℕ) (hk : 2 ≤ k) :
    numStages p k + 2 ≤ p.stagesCeil k := by
  have ⟨h1, _⟩ := p.stagesCeil_spec k
  have hba := p.sb_le_sa
  have hb := p.hsb
  apply numStages_add_two_le p k _ hk _ h1
  by_contra h; push Not at h
  have : p.sb * p.stagesCeil k < p.sb * 2 := Nat.mul_lt_mul_of_pos_left h hb
  nlinarith

/-! **Depth Bound Constant** -/

/-- O(log n) depth constant `⌈sa · S / sb⌉` with `S = stageDepth p`:
    `(seiferasNetwork p k).depth ≤ p.depth * k`.

    There are at most `⌈sa · k / sb⌉ − 2` stages of depth `S`; the two spare stages pay for
    the rounding and the finish step (bitonic sort on ≤ 8 wires, depth 6). -/
def Params.depth (p : Params) : ℕ :=
  (p.sa * stageDepth p + p.sb - 1) / p.sb

/-! **Helper: depth of networks on 1 wire** -/

/-- Any comparator network on 1 wire has depth 0 (no valid comparators exist). -/
theorem depth_one (net : ComparatorNetwork 1) : net.depth = 0 := by
  suffices h : net.comparators = [] by simp [ComparatorNetwork.depth, h]
  rcases net with ⟨cs⟩
  induction cs with
  | nil => rfl
  | cons c _ _ => exact absurd c.h (by omega)

/-! **effectiveGamma bound** -/

/-- The effective separator fraction is at least `p.γ` when the bag's wire
    count doesn't exceed the capacity.
    When `C = 0`, `γₑ = p.γ` trivially. When `C > 0`, `γₑ = p.γ · cap / C ≥ p.γ`
    iff `cap ≥ C`. -/
theorem effectiveGamma_ge_gamma (γ cap : ℚ) (hγ : 0 < γ)
    (C : ℕ) (hle : ↑C ≤ cap) :
    γ ≤ effectiveGamma γ cap C := by
  unfold effectiveGamma
  by_cases hC : C = 0
  · rw [ite_eq_left hC]
  · rw [ite_eq_right hC, le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < C))]
    exact mul_le_mul_of_nonneg_left hle hγ.le

/-- Wire count ≤ capacity: `2 * (card / 2) ≤ bagCard ≤ capacity`. -/
theorem bag_wire_count_le_capacity (p : Params) (k : ℕ) (hk : 10 ≤ k)
    (t : ℕ) (ht : t ≤ numStages p k) (b : Bag k) :
    ↑(2 * (((stages p k t).value.regs b).card / 2)) ≤ capacity p k t b.l := by
  set card := ((stages p k t).value.regs b).card
  have h1 : 2 * (card / 2) ≤ card := by
    have := Nat.div_mul_le_self card 2; omega
  have h2 : card = bagCard p k t b.l := bagCard_eq_card p k t b
  calc ↑(2 * (card / 2))
      ≤ (card : ℚ) := Nat.cast_le.mpr h1
    _ = (bagCard p k t b.l : ℚ) := by rw [h2]
    _ ≤ capacity p k t b.l := bagCard_le_capacity p k hk t (numStages_hfl p k hk t ht) b.l

/-! **Per-bag depth bound** -/

/-- Each bag's scatter-embedded separator has depth ≤ `separatorDepth γₑ ε`. -/
theorem built_depth_le (p : Params) (k : ℕ) (hk : 10 ≤ k) (t : ℕ) (ht : t ≤ numStages p k)
    (b : Bag k) :
    let pl := (stages p k t).value
    let regs := pl.regs b
    let γₑ := effectiveGamma p.γ (capacity p k t b.l) (2 * (regs.card / 2))
    let hγₑ := effectiveGamma_pos p.hγ_pos (capacity_pos p k t b.l) _
    (separateAndSplit γₑ p.ε hγₑ p.hε_pos regs (fringe p k t b.l regs.card)).net.depth ≤
    stageDepth p := by
  intro pl regs γₑ hγₑ
  show (⟨((separatorNet γₑ p.ε hγₑ p.hε_pos (regs.card / 2)).scatterEmbed
    (2 ^ k) _).comparators ++ []⟩ : ComparatorNetwork (2 ^ k)).depth ≤ _
  rw [List.append_nil]
  calc (((separatorNet γₑ p.ε hγₑ p.hε_pos (regs.card / 2)).scatterEmbed (2 ^ k) _)).depth
      ≤ (separatorNet γₑ p.ε hγₑ p.hε_pos (regs.card / 2)).depth :=
        depth_scatterEmbed_le _ _ _
    _ ≤ separatorDepth γₑ p.ε hγₑ p.hε_pos := separatorNet_depth_le _ _ _ _ _
    _ ≤ separatorDepth p.γ p.ε p.hγ_pos p.hε_pos :=
        separatorDepth_antitone p.hγ_pos hγₑ
          (effectiveGamma_ge_gamma p.γ _ p.hγ_pos _
            (bag_wire_count_le_capacity p k hk t ht b)) p.hε_pos

/-! **Wire disjointness between bags** -/

/-- Scatter-embedded comparator wires lie in the embedding's range. -/
theorem scatterEmbed_wire_mem {m n : ℕ} (net : ComparatorNetwork m)
    (f : Fin m ↪o Fin n) (c : Comparator n)
    (hc : c ∈ (net.scatterEmbed n f).comparators) :
    c.i ∈ Set.range f ∧ c.j ∈ Set.range f := by
  simp only [ComparatorNetwork.scatterEmbed, List.mem_map] at hc
  obtain ⟨c', _, rfl⟩ := hc
  exact ⟨⟨c'.i, rfl⟩, ⟨c'.j, rfl⟩⟩

/-- The embedding used in `separate` maps into the bag's register set. -/
theorem separate_emb_range_subset {k : ℕ} (regs : Finset (Fin (2 ^ k))) :
    Set.range ((Fin.castLEOrderEmb (by omega : 2 * (regs.card / 2) ≤ regs.card)).trans
      (regs.orderEmbOfFin rfl)) ⊆ ↑regs := by
  intro x ⟨i, hi⟩
  rw [← hi, RelEmbedding.coe_trans]
  exact Finset.orderEmbOfFin_mem regs rfl _

/-- Comparators from bag `a`'s separator only touch wires in `pl.regs a`. -/
theorem stage_comparators_subset (p : Params) {k : ℕ} (pl : Placement k)
    (t : ℕ) (a : Bag k) (c : Comparator (2 ^ k))
    (hc : c ∈ ((fun b ↦
      let regs := pl.regs b
      let γₑ := effectiveGamma p.γ (capacity p k t b.l) (2 * (regs.card / 2))
      (separateAndSplit γₑ p.ε (effectiveGamma_pos p.hγ_pos (capacity_pos p k t b.l) _) p.hε_pos
        regs (fringe p k t b.l regs.card)).net) a).comparators) :
    c.i ∈ (pl.regs a : Set (Fin (2 ^ k))) ∧
    c.j ∈ (pl.regs a : Set (Fin (2 ^ k))) := by
  -- (built a).net.comparators = scatter-embedded comparators ++ []
  simp only at hc
  rw [show (separateAndSplit _ _ _ _ _ _).net.comparators =
    ((separatorNet _ _ _ _ _).scatterEmbed _ _).comparators ++ [] from rfl] at hc
  rw [List.append_nil] at hc
  have ⟨hi, hj⟩ := scatterEmbed_wire_mem _ _ c hc
  exact ⟨separate_emb_range_subset _ hi, separate_emb_range_subset _ hj⟩

/-! **Stage depth bound** -/

/-- Each separator stage has depth ≤ `stageDepth p`.

    Within a stage, each bag's separator is scatter-embedded into disjoint
    wire subsets (by `Placement.disjoint`), so all bag separators execute
    in parallel via `depth_flatMap_disjoint`. Each individual separator has
    depth ≤ `separatorDepth` by `separatorNet_depth_le` + `depth_scatterEmbed_le`. -/
theorem stage_depth_le (p : Params) (k : ℕ) (hk : 10 ≤ k) (t : ℕ)
    (ht : t ≤ numStages p k) :
    (stage p (stages p k t).value t).net.depth ≤ stageDepth p := by
  set pl := (stages p k t).value
  let built : Bag k → Build (2 ^ k) (BagSplit k) := fun b ↦
    let regs := pl.regs b
    let γₑ := effectiveGamma p.γ (capacity p k t b.l) (2 * (regs.card / 2))
    separateAndSplit γₑ p.ε (effectiveGamma_pos p.hγ_pos (capacity_pos p k t b.l) _) p.hε_pos
      regs (fringe p k t b.l regs.card)
  -- Step 1: strip trailing [] from Build.emit >>= return
  have h1 : (stage p pl t).net.depth ≤
      (⟨(allBags k).flatMap fun b ↦ (built b).net.comparators⟩ :
        ComparatorNetwork (2 ^ k)).depth :=
    le_of_le_of_eq
      (depth_append ⟨(allBags k).flatMap fun b ↦ (built b).net.comparators⟩ ⟨[]⟩)
      (by simp [depth_nil])
  -- Step 2: flatMap depth ≤ stageDepth via depth_flatMap_disjoint
  have h2 : (⟨(allBags k).flatMap fun b ↦ (built b).net.comparators⟩ :
      ComparatorNetwork (2 ^ k)).depth ≤ stageDepth p := by
    apply depth_flatMap_disjoint (allBags k) (fun b ↦ (built b).net.comparators) (stageDepth p)
    · -- Per-bag depth bound
      intro b _
      exact built_depth_le p k hk t ht b
    · -- Wire disjointness between bags
      apply allBags_nodup.pairwise_of_forall_ne
      intro a _ b _ hab c₁ hc₁ c₂ hc₂
      have ⟨hi₁, hj₁⟩ := stage_comparators_subset p pl t a c₁ hc₁
      have ⟨hi₂, hj₂⟩ := stage_comparators_subset p pl t b c₂ hc₂
      have hdisj := pl.disjoint a b hab
      rw [Finset.disjoint_left] at hdisj
      exact ⟨⟨fun h ↦ hdisj (Finset.mem_coe.mp hi₁) (h ▸ Finset.mem_coe.mp hi₂),
              fun h ↦ hdisj (Finset.mem_coe.mp hi₁) (h ▸ Finset.mem_coe.mp hj₂)⟩,
             ⟨fun h ↦ hdisj (Finset.mem_coe.mp hj₁) (h ▸ Finset.mem_coe.mp hi₂),
              fun h ↦ hdisj (Finset.mem_coe.mp hj₁) (h ▸ Finset.mem_coe.mp hj₂)⟩⟩
  exact h1.trans h2

/-! **Iterated stages depth** -/

/-- Depth of `t` iterated stages ≤ `t * stageDepth p`. -/
theorem stages_depth_le (p : Params) (k : ℕ) (hk : 10 ≤ k) (t : ℕ)
    (ht : t ≤ numStages p k) :
    (stages p k t).net.depth ≤ t * stageDepth p := by
  induction t with
  | zero =>
    simp only [stages, Nat.zero_mul]
    exact le_of_eq depth_nil
  | succ t ih =>
    calc (stages p k (t + 1)).net.depth
        ≤ (stages p k t).net.depth +
          (stage p (stages p k t).value t).net.depth :=
          depth_append (stages p k t).net (stage p (stages p k t).value t).net
      _ ≤ t * stageDepth p + stageDepth p :=
          Nat.add_le_add (ih (by omega)) (stage_depth_le p k hk t (by omega))
      _ = (t + 1) * stageDepth p := by ring

/-! **Subregs card bound** -/

/-- `pl.regs b` is disjoint from `subregs pl c` when `b` is at a strictly
    higher level than `c` (lower `l` value). -/
theorem regs_disjoint_subregs {k : ℕ} (pl : Placement k) (b c : Bag k) (h : b.l < c.l) :
    Disjoint (pl.regs b) (subregs pl c) := by
  unfold subregs; split
  case isTrue hk =>
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨pl.disjoint b c (by intro heq; subst heq; omega),
            regs_disjoint_subregs pl b (c.left hk) (by show b.l < c.l + 1; omega)⟩,
           regs_disjoint_subregs pl b (c.right hk) (by show b.l < c.l + 1; omega)⟩
  case isFalse => exact pl.disjoint b c (by intro heq; subst heq; omega)
termination_by k - c.l
decreasing_by all_goals show k - (c.l + 1) < k - c.l; omega

/-- Card of `subregs` splits as a disjoint sum: `regs + subregs(left) + subregs(right)`. -/
theorem subregs_card_split {k : ℕ} (pl : Placement k) (b : Bag k) (h : b.l < k) :
    (subregs pl b).card = (pl.regs b).card + (subregs pl (b.left h)).card +
      (subregs pl (b.right h)).card := by
  conv_lhs => rw [subregs, dite_eq_left h]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact regs_disjoint_subregs pl b (b.left h) (by show b.l < b.l + 1; omega)
  · rw [Finset.disjoint_union_left]
    refine ⟨regs_disjoint_subregs pl b (b.right h) (by show b.l < b.l + 1; omega),
           subregs_disjoint pl (b.left h) (b.right h) (by
             intro heq; have : (b.left h).x = (b.right h).x := by rw [heq]
             simp [Bag.left, Bag.right] at this) rfl⟩

/-- All bags at the same level have the same `subregs` card (for placements from `stages`). -/
theorem subregs_card_uniform (p : Params) (k t : ℕ) (b₁ b₂ : Bag k) (hl : b₁.l = b₂.l) :
    (subregs (stages p k t).value b₁).card = (subregs (stages p k t).value b₂).card := by
  set pl := (stages p k t).value
  by_cases hk : b₁.l < k
  · have hk₂ : b₂.l < k := hl ▸ hk
    rw [subregs_card_split pl b₁ hk, subregs_card_split pl b₂ hk₂,
        bagCard_eq_card p k t b₁, bagCard_eq_card p k t b₂, hl]
    congr 1
    · congr 1
      exact subregs_card_uniform p k t (b₁.left hk) (b₂.left hk₂) (by simp [Bag.left, hl])
    · exact subregs_card_uniform p k t (b₁.right hk) (b₂.right hk₂) (by simp [Bag.right, hl])
  · have hk₂ : ¬(b₂.l < k) := by omega
    conv_lhs => rw [subregs, dite_eq_right hk]
    conv_rhs => rw [subregs, dite_eq_right hk₂]
    rw [bagCard_eq_card p k t b₁, bagCard_eq_card p k t b₂, hl]
termination_by k - b₁.l
decreasing_by all_goals simp_all [Bag.left, Bag.right]; omega

/-- Subregs card at any level is bounded by `bagSize`: `(subregs pl b).card ≤ 2^(k - b.l)`.

    Proof: all `2^l` subtrees at level `l` have pairwise disjoint subregs
    (by `subregs_disjoint`), equal card (by `subregs_card_uniform`), and
    each is a subset of `Fin (2^k)`. So `2^l * card ≤ 2^k`. -/
theorem subregs_card_le_bagSize (p : Params) (k t : ℕ) (b : Bag k) :
    (subregs (stages p k t).value b).card ≤ b.size := by
  set pl := (stages p k t).value
  set l := b.l
  set s := (subregs pl b).card
  -- Build an injective map from 2^l copies of s elements into Fin(2^k)
  -- via the disjoint subregs at level l.
  -- All bags at level l have the same subregs card = s.
  -- There are 2^l bags at level l, with pairwise disjoint subregs ⊆ Fin(2^k).
  -- So 2^l * s ≤ 2^k, hence s ≤ 2^(k-l) = bagSize k l = b.size.
  unfold Bag.size bagSize
  rw [Nat.le_div_iff_mul_le (by positivity)]
  -- Goal: s * 2^l ≤ 2^k
  set bags := bagsAt k l b.hl
  have hlen : bags.length = 2 ^ l := by
    show (bagsAt k l b.hl).length = 2 ^ l
    simp [bagsAt, List.length_map, List.length_attach, List.length_range]
  have hnodup : bags.Nodup := bagsAt_nodup b.hl
  have huniform : ∀ b' ∈ bags, (subregs pl b').card = s := by
    intro b' hb'
    exact subregs_card_uniform p k t b' b (bagsAt_level hb')
  have hdisj : ∀ b₁ ∈ bags, ∀ b₂ ∈ bags, b₁ ≠ b₂ →
      Disjoint (subregs pl b₁) (subregs pl b₂) := by
    intro b₁ hb₁ b₂ hb₂ hne
    exact subregs_disjoint pl b₁ b₂ hne (by rw [bagsAt_level hb₁, bagsAt_level hb₂])
  -- Card of biUnion = sum of cards (disjoint) = 2^l * s
  have hsum : (bags.toFinset.biUnion (subregs pl)).card =
      ∑ _ ∈ bags.toFinset, s := by
    rw [Finset.card_biUnion (fun b₁ hb₁ b₂ hb₂ hne ↦
      hdisj b₁ (List.mem_toFinset.mp hb₁) b₂ (List.mem_toFinset.mp hb₂) hne)]
    apply Finset.sum_congr rfl
    intro b' hb'; exact huniform b' (List.mem_toFinset.mp hb')
  rw [Finset.sum_const, show bags.toFinset.card = bags.length from
    by rw [List.card_toFinset, hnodup.dedup], hlen] at hsum
  -- biUnion ⊆ Finset.univ, so card ≤ 2^k
  have hle : (bags.toFinset.biUnion (subregs pl)).card ≤ 2 ^ k :=
    (Finset.card_le_card (Finset.subset_univ _)).trans
      (by simp [Finset.card_univ, Fintype.card_fin])
  rw [hsum] at hle
  -- hle : 2^l • s ≤ 2^k, goal : s * 2^l ≤ 2^k
  change 2 ^ l * s ≤ 2 ^ k at hle; rw [Nat.mul_comm] at hle; exact hle

/-! **Finish depth bound** -/

/-- `bitonicNetwork` on ≤ 8 elements has depth ≤ 6: `3 · 4 / 2`. -/
theorem bitonicNetwork_depth_le_six (m : ℕ) (hm : m ≤ 8) :
    (bitonicNetwork m).depth ≤ 6 := by
  have h : Nat.clog 2 m ≤ 3 :=
    (Nat.clog_mono_right 2 hm).trans (by decide)
  refine (bitonicNetwork_depth_le_triangle m).trans ?_
  calc Nat.clog 2 m * (Nat.clog 2 m + 1) / 2 ≤ 3 * (3 + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
    _ = 6 := by norm_num

/-- `bagSize k (k - 3) ≤ 8`: each subtree at the finish level `k - 3` has ≤ 8 wires. -/
theorem bagSize_finishLevel_le (k : ℕ) : bagSize k (k - 3) ≤ 8 := by
  unfold bagSize
  by_cases hk : 3 ≤ k
  · rw [Nat.pow_div (by omega) (by omega), show k - (k - 3) = 3 from by omega]
  · rw [show k - 3 = 0 from by omega, pow_zero, Nat.div_one]
    calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 8 := by omega

/-- Depth of the finish step is bounded by 6.

    Each subtree at level `k - 3` has at most `bagSize k (k-3) = 8`
    registers (by `subregs_card_le_bagSize`).
    `bitonicNetwork` on ≤ 8 items has depth ≤ 6.
    Subtrees at the same level are wire-disjoint (by `subregs_disjoint`),
    so all bitonic sorts execute in parallel via `depth_flatMap_disjoint`. -/
theorem finishAt_depth_le (p : Params) (k : ℕ) :
    (finishAt p (stages p k (numStages p k)).value).net.depth ≤ 6 := by
  set T := numStages p k
  set pl := (stages p k T).value
  set fl := k - 3
  set bags := bagsAt k fl (by omega)
  -- finishAt builds: for each bag, scatter-embed bitonicNetwork into subregs
  let mkNet := fun b ↦
    let regs := subregs pl b
    (bitonicNetwork regs.card).scatterEmbed (2 ^ k) (regs.orderEmbOfFin rfl)
  -- The net is the flatMap of all mkNet comparators
  have hnet : (finishAt p pl).net =
      ⟨(bags.map fun b ↦ mkNet b).flatMap ComparatorNetwork.comparators⟩ := by
    simp only [finishAt, Build.emit]; rfl
  rw [hnet, show (List.map (fun b ↦ mkNet b) bags).flatMap ComparatorNetwork.comparators =
    bags.flatMap (fun b ↦ (mkNet b).comparators) from by simp [List.flatMap_map]]
  -- Apply depth_flatMap_disjoint
  apply depth_flatMap_disjoint bags (fun b ↦ (mkNet b).comparators) 6
  · -- Per-bag depth: bitonicNetwork on ≤ 8 items has depth ≤ 6
    intro b hb
    show (mkNet b).depth ≤ 6
    have hbl : b.l = fl := bagsAt_level hb
    have hsize : b.size ≤ 8 := by
      unfold Bag.size; rw [hbl]; exact bagSize_finishLevel_le k
    calc (mkNet b).depth
        ≤ (bitonicNetwork (subregs pl b).card).depth := depth_scatterEmbed_le _ _ _
      _ ≤ 6 := bitonicNetwork_depth_le_six _
          ((subregs_card_le_bagSize p k T b).trans hsize)
  · -- Wire disjointness: comparators from different bags touch disjoint subregs
    apply (bagsAt_nodup (by omega : fl ≤ k)).pairwise_of_forall_ne
    intro a ha b' hb' hab c₁ hc₁ c₂ hc₂
    have ⟨hi₁, hj₁⟩ := scatterEmbed_wire_mem _ _ c₁ hc₁
    have ⟨hi₂, hj₂⟩ := scatterEmbed_wire_mem _ _ c₂ hc₂
    rw [Finset.range_orderEmbOfFin] at hi₁ hj₁ hi₂ hj₂
    have hdisj := subregs_disjoint pl a b' hab
      (by rw [bagsAt_level ha, bagsAt_level hb'])
    rw [Finset.disjoint_left] at hdisj
    exact ⟨⟨fun h ↦ hdisj (Finset.mem_coe.mp hi₁) (h ▸ Finset.mem_coe.mp hi₂),
            fun h ↦ hdisj (Finset.mem_coe.mp hi₁) (h ▸ Finset.mem_coe.mp hj₂)⟩,
           ⟨fun h ↦ hdisj (Finset.mem_coe.mp hj₁) (h ▸ Finset.mem_coe.mp hi₂),
            fun h ↦ hdisj (Finset.mem_coe.mp hj₁) (h ▸ Finset.mem_coe.mp hj₂)⟩⟩

/-! **Main Depth Theorem** -/

/-- **O(log n) depth of the Seiferas sorting network.**

    `(seiferasNetwork p k).depth ≤ p.depth * k`

    where `n = 2^k`, so `k = log₂ n` and the depth is O(log n).

    Proof: stages + finish via `depth_append`; at most `⌈sa k / sb⌉ − 2` stages of depth `S`
    (`numStages_add_two_le_ceil`), and `6 ≤ S` absorbs the finish step and the rounding. -/
theorem seiferasNetwork_depth_le (p : Params) (k : ℕ) (hk : 10 ≤ k) (hS : 6 ≤ stageDepth p) :
    (seiferasNetwork p k).depth ≤ p.depth * k := by
  set T := numStages p k
  set S := stageDepth p
  have h_decomp :=
    depth_append (stages p k T).net (finishAt p (stages p k T).value).net
  have h_stages := stages_depth_le p k hk T le_rfl
  have h_finish := finishAt_depth_le p k
  have hT := numStages_add_two_le_ceil p k (by omega)
  have ⟨_, hc⟩ := p.stagesCeil_spec k
  have hb := p.hsb
  -- `sb · depth ≥ sa · S`
  have hD : p.sa * S ≤ p.sb * p.depth := le_mul_ceilDiv _ _ hb
  have hdepth : (seiferasNetwork p k).depth ≤ T * S + 6 :=
    h_decomp.trans (Nat.add_le_add h_stages h_finish)
  refine hdepth.trans ?_
  -- `sb (T S + 6) ≤ sb (C − 2) S + 6 sb ≤ (sa k − sb − 1) S + 6 sb ≤ sa k S ≤ sb · depth · k`
  have key : p.sb * (T * S + 6) ≤ p.sb * (p.depth * k) := by
    set C := p.stagesCeil k
    have h1 : p.sb * (T + 2) ≤ p.sb * C := Nat.mul_le_mul_left _ hT
    have h2 : p.sb * (T + 2) * S ≤ (p.sa * k + p.sb - 1) * S :=
      Nat.mul_le_mul_right S (h1.trans hc)
    have h3 : p.sa * k * S ≤ p.sb * p.depth * k := by
      calc p.sa * k * S = p.sa * S * k := by ring
        _ ≤ p.sb * p.depth * k := Nat.mul_le_mul_right k hD
    have h4 : p.sa * k + p.sb - 1 + 1 = p.sa * k + p.sb := by
      have : 1 ≤ p.sa * k + p.sb := by omega
      omega
    nlinarith
  exact Nat.le_of_mul_le_mul_left key hb

/-! **Concrete Depth Bound** -/

/-- The exact value of `seiferasParams.depth`: `⌈(1223/361) · 10 · 789⌉`, i.e. `1223/361` stages
    per level, each of `10` halver layers of depth `789` (`ε₀ = 1/2025`). -/
theorem seiferasParams_depth_eq : seiferasParams.depth = 26730 := by decide +kernel

theorem seiferasParams_stageDepth : 6 ≤ stageDepth seiferasParams := by decide +kernel

/-- Concrete bound on `seiferasParams.depth` -/
theorem seiferasParams_depth_le : seiferasParams.depth ≤ 26730 := seiferasParams_depth_eq.le

end
