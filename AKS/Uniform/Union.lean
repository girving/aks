module
/-
  # Unions of Embedded Parts

  `Parts n size` describes disjoint parts of `n` wires, part `j` an order-embedded copy of
  `size j` wires, with `locate` giving each wire's part and position. Running a layered network
  on every part at once is `Parts.union`; layer `τ` pairs two wires when they lie in one part and
  are paired there. `Parts.union_exec` shows the union acts on each part exactly as that part's
  network acts on the part's wires, and leaves wires outside every part alone. Bags of the bag
  tree and blocks of a block round are both such parts.
-/

public import AKS.Uniform.Exec

@[expose] public section

namespace Uniform

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- Disjoint order-embedded parts of `n` wires, part `j` of `size j` wires, with a function
    locating each wire. -/
structure Parts (n : ℕ) (size : ℕ → ℕ) where
  count : ℕ
  emb : (j : ℕ) → Fin (size j) ↪o Fin n
  locate : Fin n → Option (Σ j, Fin (size j))
  locate_emb : ∀ j a, j < count → locate (emb j a) = some ⟨j, a⟩
  emb_locate : ∀ w j a, locate w = some ⟨j, a⟩ → j < count ∧ emb j a = w

theorem Layered.partner_symm {m : ℕ} (L : Layered m) {τ : ℕ} {a b : Fin m}
    (h : L.partner τ a = some b) : L.partner τ b = some a := by
  unfold Layered.partner at h ⊢
  cases hl : L.layers[τ]? with
  | none => rw [hl] at h; simp at h
  | some l => rw [hl] at h; simp only [Option.bind_some] at h ⊢; exact l.symm _ _ h

theorem Layered.partner_irrefl {m : ℕ} (L : Layered m) (τ : ℕ) (a : Fin m) : L.partner τ a ≠ some a := by
  unfold Layered.partner
  cases hl : L.layers[τ]? with
  | none => simp
  | some l => simpa using l.irrefl a

namespace Parts

variable {size : ℕ → ℕ} (P : Parts n size) (L : (j : ℕ) → Layered (size j))

/-- The partner of `w` in layer `τ` of the union: its partner within its part, if any. -/
def partner (τ : ℕ) (w : Fin n) : Option (Fin n) :=
  match P.locate w with
  | none => none
  | some ⟨j, a⟩ => ((L j).partner τ a).map (P.emb j)

theorem partner_emb {j : ℕ} (hj : j < P.count) (τ : ℕ) (a : Fin (size j)) :
    P.partner L τ (P.emb j a) = ((L j).partner τ a).map (P.emb j) := by
  simp [partner, P.locate_emb j a hj]

theorem partner_of_locate_none {w : Fin n} (h : P.locate w = none) (τ : ℕ) : P.partner L τ w = none := by
  simp [partner, h]

/-- Layer `τ` of the union. -/
def layer (τ : ℕ) : Layer n where
  partner := P.partner L τ
  symm w w' h := by
    cases hw : P.locate w with
    | none => rw [P.partner_of_locate_none L hw] at h; simp at h
    | some x =>
      obtain ⟨j, a⟩ := x
      obtain ⟨hj, rfl⟩ := P.emb_locate w j a hw
      rw [P.partner_emb L hj] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [P.partner_emb L hj, Layered.partner_symm _ hb]
      rfl
  irrefl w h := by
    cases hw : P.locate w with
    | none => rw [P.partner_of_locate_none L hw] at h; simp at h
    | some x =>
      obtain ⟨j, a⟩ := x
      obtain ⟨hj, rfl⟩ := P.emb_locate w j a hw
      rw [P.partner_emb L hj] at h
      obtain ⟨b, hb, hba⟩ := Option.map_eq_some_iff.mp h
      rw [(P.emb j).injective hba] at hb
      exact Layered.partner_irrefl _ _ _ hb

/-- All parts' networks at once, as `D` layers. -/
def union (D : ℕ) : Layered n := ⟨(List.range D).map (P.layer L)⟩

theorem union_partner {D τ : ℕ} (hτ : τ < D) (w : Fin n) :
    (P.union L D).partner τ w = P.partner L τ w := by
  simp [Layered.partner, union, List.getElem?_map, List.getElem?_range hτ, layer]

end Parts

/-! **Execution** -/

theorem Layer.apply_none {m : ℕ} {L : Layer m} {v : Fin m → α} {w : Fin m} (h : L.partner w = none) :
    L.apply v w = v w := by
  simp [Layer.apply, h]

theorem Layer.apply_some {m : ℕ} {L : Layer m} {v : Fin m → α} {w p : Fin m} (h : L.partner w = some p) :
    L.apply v w = if w < p then min (v w) (v p) else max (v w) (v p) := by
  simp [Layer.apply, h]

/-- Folding a prefix one layer longer applies that layer, if it exists. -/
theorem foldl_take_succ {m : ℕ} (ls : List (Layer m)) (τ : ℕ) (v : Fin m → α) :
    (ls.take (τ + 1)).foldl (fun v l ↦ l.apply v) v =
      match ls[τ]? with
      | none => (ls.take τ).foldl (fun v l ↦ l.apply v) v
      | some l => l.apply ((ls.take τ).foldl (fun v l ↦ l.apply v) v) := by
  rw [List.take_add_one, List.foldl_append]
  cases ls[τ]? <;> rfl

namespace Parts

variable {size : ℕ → ℕ} (P : Parts n size) (L : (j : ℕ) → Layered (size j))

/-- After `τ` layers, the union agrees on each part with that part's first `τ` layers, and
    leaves wires outside every part unchanged. -/
theorem prefix_exec (v : Fin n → α) : ∀ τ,
    (∀ j a, j < P.count →
      ((List.range τ).map (P.layer L)).foldl (fun v l ↦ l.apply v) v (P.emb j a) =
        ((L j).layers.take τ).foldl (fun v l ↦ l.apply v) (v ∘ P.emb j) a) ∧
    (∀ w, P.locate w = none →
      ((List.range τ).map (P.layer L)).foldl (fun v l ↦ l.apply v) v w = v w)
  | 0 => ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | τ + 1 => by
    obtain ⟨ih1, ih2⟩ := prefix_exec v τ
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    refine ⟨fun j a hj ↦ ?_, fun w hw ↦ ?_⟩
    · rw [foldl_take_succ]
      have hP := P.partner_emb L hj τ a
      cases hl : (L j).layers[τ]? with
      | none =>
        have h0 : (L j).partner τ a = none := by simp [Layered.partner, hl]
        rw [Layer.apply_none (show (P.layer L τ).partner (P.emb j a) = none by simp [layer, hP, h0])]
        exact ih1 j a hj
      | some l =>
        have hp : (L j).partner τ a = l.partner a := by simp [Layered.partner, hl]
        dsimp only
        cases hb : l.partner a with
        | none =>
          rw [Layer.apply_none (show (P.layer L τ).partner (P.emb j a) = none by
            simp [layer, hP, hp, hb]), Layer.apply_none hb]
          exact ih1 j a hj
        | some b =>
          rw [Layer.apply_some (show (P.layer L τ).partner (P.emb j a) = some (P.emb j b) by
            simp [layer, hP, hp, hb]), Layer.apply_some hb, ih1 j a hj, ih1 j b hj]
          simp only [(P.emb j).lt_iff_lt]
    · rw [Layer.apply_none (show (P.layer L τ).partner w = none by
        simp [layer, P.partner_of_locate_none L hw])]
      exact ih2 w hw

/-- The union runs each part's network on that part's wires, and leaves other wires alone. -/
theorem union_exec (D : ℕ) (hD : ∀ j < P.count, (L j).layers.length ≤ D) (v : Fin n → α) :
    (∀ j a, j < P.count → (P.union L D).net.exec v (P.emb j a) = (L j).net.exec (v ∘ P.emb j) a) ∧
    (∀ w, P.locate w = none → (P.union L D).net.exec v w = v w) := by
  obtain ⟨h1, h2⟩ := P.prefix_exec L v D
  refine ⟨fun j a hj ↦ ?_, fun w hw ↦ ?_⟩
  · rw [Layered.exec_net, Layered.exec_net, union, h1 j a hj, List.take_of_length_le (hD j hj)]
  · rw [Layered.exec_net, union, h2 w hw]

theorem emb_disjoint {j j' : ℕ} (hj : j < P.count) (hj' : j' < P.count) {a : Fin (size j)}
    {b : Fin (size j')} (h : P.emb j a = P.emb j' b) : j = j' := by
  have h1 := P.locate_emb j a hj
  rw [h, P.locate_emb j' b hj'] at h1
  exact (congrArg Sigma.fst (Option.some.inj h1)).symm

/-- Running scatter-embedded networks on distinct parts one after another acts on each part as
    its network, and leaves wires outside those parts alone. -/
theorem flatMap_exec (M : (j : ℕ) → ComparatorNetwork (size j)) (v : Fin n → α) :
    ∀ js : List ℕ, js.Nodup → (∀ j ∈ js, j < P.count) →
    (∀ j ∈ js, ∀ a, (⟨js.flatMap fun j ↦ ((M j).scatterEmbed n (P.emb j)).comparators⟩ :
        ComparatorNetwork n).exec v (P.emb j a) = (M j).exec (v ∘ P.emb j) a) ∧
    (∀ w, (∀ j ∈ js, ∀ a, P.emb j a ≠ w) →
      (⟨js.flatMap fun j ↦ ((M j).scatterEmbed n (P.emb j)).comparators⟩ :
        ComparatorNetwork n).exec v w = v w)
  | [], _, _ => ⟨fun _ h ↦ by simp at h, fun _ _ ↦ rfl⟩
  | j₀ :: js, hnd, hlt => by
    rw [List.nodup_cons] at hnd
    have hlt' : ∀ j ∈ js, j < P.count := fun j hj ↦ hlt j (List.mem_cons_of_mem _ hj)
    have hj₀ := hlt j₀ List.mem_cons_self
    simp only [List.flatMap_cons]
    have happ := fun (u : Fin n → α) ↦ ComparatorNetwork.exec_append
      ((M j₀).scatterEmbed n (P.emb j₀))
      ⟨js.flatMap fun j ↦ ((M j).scatterEmbed n (P.emb j)).comparators⟩ u
    simp only at happ
    set v' := ((M j₀).scatterEmbed n (P.emb j₀)).exec v
    obtain ⟨ih1, ih2⟩ := flatMap_exec M v' js hnd.2 hlt'
    have hout : ∀ j ∈ js, ∀ b, v' (P.emb j b) = v (P.emb j b) := fun j hj b ↦
      ComparatorNetwork.scatterEmbed_exec_outside _ _ _ _ _ fun ⟨c, hc⟩ ↦
        hnd.1 (P.emb_disjoint hj₀ (hlt' j hj) hc ▸ hj)
    refine ⟨fun j hj a ↦ ?_, fun w hw ↦ ?_⟩
    · rw [happ]
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [ih2 _ fun j' hj' b hb ↦ hnd.1 (P.emb_disjoint (hlt' j' hj') hj₀ hb ▸ hj')]
        exact ComparatorNetwork.scatterEmbed_exec_inside _ _ _ _ _
      · rw [ih1 j hj a]
        congr 1
        funext b
        exact hout j hj b
    · rw [happ, ih2 w fun j hj a ↦ hw j (List.mem_cons_of_mem _ hj) a]
      exact ComparatorNetwork.scatterEmbed_exec_outside _ _ _ _ _
        fun ⟨c, hc⟩ ↦ hw j₀ List.mem_cons_self c hc

/-- If each part's layered network executes as `M j`, the union executes as the scatter-embedded
    networks `M j` run one after another over all parts. -/
theorem union_exec_eq (D : ℕ) (hD : ∀ j < P.count, (L j).layers.length ≤ D)
    (M : (j : ℕ) → ComparatorNetwork (size j))
    (hM : ∀ j < P.count, ∀ u : Fin (size j) → α, (L j).net.exec u = (M j).exec u)
    (js : List ℕ) (hnd : js.Nodup) (hjs : ∀ j, j ∈ js ↔ j < P.count) (v : Fin n → α) :
    (P.union L D).net.exec v =
      (⟨js.flatMap fun j ↦ ((M j).scatterEmbed n (P.emb j)).comparators⟩ :
        ComparatorNetwork n).exec v := by
  obtain ⟨u1, u2⟩ := P.union_exec L D hD v
  obtain ⟨f1, f2⟩ := P.flatMap_exec M v js hnd fun j hj ↦ (hjs j).mp hj
  funext w
  cases hw : P.locate w with
  | none =>
    rw [u2 w hw, f2 w fun j hj a ha ↦ by
      rw [← ha, P.locate_emb j a ((hjs j).mp hj)] at hw; simp at hw]
  | some x =>
    obtain ⟨j, a⟩ := x
    obtain ⟨hj, rfl⟩ := P.emb_locate w j a hw
    rw [u1 j a hj, f1 j ((hjs j).mpr hj) a, hM j hj]

end Parts

end Uniform

end
