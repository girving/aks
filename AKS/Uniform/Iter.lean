module
/-
  # Iterated Networks

  `Layered.iter L T` runs the networks `L 0, …, L (T - 1)` one after the other. Its comparators
  are the stages' comparators in order (`Layered.net_iter`), the shape of a network built by a
  `Build` recursion `B (t + 1) = B t >>= step t` (`Build.net_iterate`), such as the bag tree's
  `stages`; `Layered.iter_equiv_build` carries stage-wise equivalences over.

  The partner of a wire at layer `τ` is found by walking the stages: the state `(s, r, f)` holds
  the stage `s` reached, the layer `r` still to skip, and `f = 0` while searching or `f = j + 1`
  once layer `τ` is found to be layer `r` of stage `j` (`locStep`, `locRes_iterate`).
-/

public import AKS.Uniform.Append
public import AKS.Uniform.Commute
public import AKS.Uniform.Lib
public import AKS.Sort.Build

@[expose] public section

namespace Uniform

variable {n : ℕ}

/-! **The iterated network** -/

/-- Stages `L 0, …, L (T - 1)` in order. -/
def Layered.iter (L : ℕ → Layered n) (T : ℕ) : Layered n :=
  ⟨(List.range T).flatMap fun s ↦ (L s).layers⟩

theorem Layered.net_iter (L : ℕ → Layered n) (T : ℕ) :
    (Layered.iter L T).net = ⟨(List.range T).flatMap fun s ↦ (L s).net.comparators⟩ := by
  simp [Layered.net, Layered.iter, List.flatMap, List.map_flatten, List.flatten_flatten]
  rfl

theorem Layered.length_iter (L : ℕ → Layered n) (T : ℕ) :
    (Layered.iter L T).layers.length = ((List.range T).map fun s ↦ (L s).layers.length).sum := by
  simp [Layered.iter, List.length_flatMap]

/-- The network of a `Build` recursion is the stages' comparators in order. -/
theorem Build.net_iterate {α : Type} (B : ℕ → Build n α) (step : ℕ → α → Build n α)
    (h0 : (B 0).net = ⟨[]⟩) (hs : ∀ t, B (t + 1) = B t >>= step t) :
    ∀ T, (B T).net.comparators = (List.range T).flatMap fun t ↦ (step t (B t).value).net.comparators
  | 0 => by rw [h0]; rfl
  | T + 1 => by
    rw [hs, Build.net_bind, List.range_succ, List.flatMap_append, Build.net_iterate B step h0 hs T]
    simp

/-- Stages equivalent to the steps of a `Build` recursion iterate to a network equivalent to it. -/
theorem Layered.iter_equiv_build {α : Type} (L : ℕ → Layered n) (B : ℕ → Build n α)
    (step : ℕ → α → Build n α) (h0 : (B 0).net = ⟨[]⟩) (hs : ∀ t, B (t + 1) = B t >>= step t)
    (T : ℕ) (hL : ∀ t < T, NetEquiv (L t).net (step t (B t).value).net) :
    NetEquiv (Layered.iter L T).net (B T).net := by
  rw [Layered.net_iter]
  show CEquiv _ (B T).net.comparators
  rw [Build.net_iterate B step h0 hs T, List.flatMap, List.flatMap]
  refine CEquiv.flatten (List.forall₂_iff_get.mpr ⟨by simp, fun j h₁ h₂ ↦ ?_⟩)
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  exact hL j (by simpa using h₁)

/-! **Finding the stage of a layer** -/

/-- One step of the stage search, with `D s` the depth of stage `s`. -/
def locStep (D : ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if x.2.2 ≠ 0 then (x.1 + 1, x.2.1, x.2.2)
  else if x.2.1 < D x.1 then (x.1 + 1, x.2.1, x.1 + 1)
  else (x.1 + 1, x.2.1 - D x.1, 0)

/-- The layer a search state points to. -/
def locRes (L : ℕ → Layered n) (x : ℕ × ℕ × ℕ) : Option (Layer n) :=
  if x.2.2 = 0 then none else (L (x.2.2 - 1)).layers[x.2.1]?

theorem locStep_found (D : ℕ → ℕ) {f : ℕ} (hf : f ≠ 0) :
    ∀ m s r, (locStep D)^[m] (s, r, f) = (s + m, r, f)
  | 0, _, _ => rfl
  | m + 1, s, r => by
    rw [Function.iterate_succ_apply, show locStep D (s, r, f) = (s + 1, r, f) by simp [locStep, hf],
      locStep_found D hf m, show s + 1 + m = s + (m + 1) by omega]

theorem locRes_iterate (L : ℕ → Layered n) :
    ∀ m s τ, locRes L ((locStep fun s ↦ (L s).layers.length)^[m] (s, τ, 0)) =
      ((List.range m).flatMap fun j ↦ (L (s + j)).layers)[τ]?
  | 0, s, τ => by simp [locRes]
  | m + 1, s, τ => by
    rw [Function.iterate_succ_apply, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_zero]
    by_cases h : τ < (L s).layers.length
    · rw [show locStep (fun s ↦ (L s).layers.length) (s, τ, 0) = (s + 1, τ, s + 1) by
          simp [locStep, h],
        locStep_found _ (by omega), List.getElem?_append_left h]
      simp [locRes]
    · rw [show locStep (fun s ↦ (L s).layers.length) (s, τ, 0) =
            (s + 1, τ - (L s).layers.length, 0) by simp [locStep, h],
        locRes_iterate L m (s + 1), List.getElem?_append_right (by omega)]
      congr 2
      funext j
      rw [show s + (j + 1) = s + 1 + j by omega]

theorem locStep_iterate_inv (D : ℕ → ℕ) (τ : ℕ) :
    ∀ j, ((locStep D)^[j] (0, τ, 0)).1 = j ∧ ((locStep D)^[j] (0, τ, 0)).2.1 ≤ τ ∧
      ((locStep D)^[j] (0, τ, 0)).2.2 ≤ j
  | 0 => by simp
  | j + 1 => by
    obtain ⟨h1, h2, h3⟩ := locStep_iterate_inv D τ j
    rw [Function.iterate_succ_apply']
    generalize (locStep D)^[j] (0, τ, 0) = x at *
    obtain ⟨s, r, f⟩ := x
    simp only at h1 h2 h3
    unfold locStep
    split_ifs <;> simp only <;> omega

/-- The partner in the iterated network, through the stage search. -/
theorem Layered.partner_iter (L : ℕ → Layered n) (T τ : ℕ) (w : Fin n) :
    (Layered.iter L T).partner τ w =
      (locRes L ((locStep fun s ↦ (L s).layers.length)^[T] (0, τ, 0))).bind fun l ↦ l.partner w := by
  rw [locRes_iterate]
  simp [Layered.partner, Layered.iter]

end Uniform

end
