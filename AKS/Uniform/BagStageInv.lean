module
/-
  # The Inverse of the Bag Placement Oracle

  The placement oracle (`BagPlace.lean`: `placeSpec`) sends a wire to its bag `(l, x)` and rank.
  Its inverse sends a bag `(l, x)` and a rank `r` to the wire: with `S` the start of the bag's
  subtree interval (`subStart`, a sum over the ancestors, `A` for a left turn and `A + L + M`
  for a right one), `A`, `M` the bag's own registers below and between its children's subtrees
  (`ownA`, `ownM`) and `L = bagN t (l + 1)` the size of each child's subtree, the wire is
  `S + r`, `S + L + r` or `S + 2L + r` as `r < A`, `r < A + M` or neither (`invSpec`).

  `invSpec_placeSpec`: the inverse undoes the oracle for every wire, unconditionally (the descent
  `descend` keeps its subtree start equal to `subStart` and stops after at most `k + 1` steps).
  So wherever the oracle is right (`PlaceCorrect`), so is the inverse. Checked on every register
  in `rust/bag-place-spec.rs`.
-/

public import AKS.Uniform.BagPlace

@[expose] public section

namespace Uniform

namespace BagPlace

variable (p : Params) (k : ℕ)

/-- The registers a bag owns below its left child's subtree (`0` for an empty bag). -/
def ownA (t l x : ℕ) : ℕ := if bagCard p k t l = 0 then 0 else bagA p k t l x

/-- The registers a bag owns between its children's subtrees (`0` for an empty bag). -/
def ownM (t l : ℕ) : ℕ := if bagCard p k t l = 0 then 0 else bagM p k t l

/-- The start of the subtree interval of bag `(l, x)` after `t` stages. -/
def subStart (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, x => subStart t l (x / 2) +
      if x % 2 = 0 then ownA p k t l (x / 2) else ownA p k t l (x / 2) + bagN p k t (l + 1) + ownM p k t l

/-- The inverse of the oracle: the wire of rank `r` in bag `(l, x)` after `t` stages. -/
def invSpec (t l x r : ℕ) : ℕ :=
  subStart p k t l x +
    if r < ownA p k t l x then r
    else if r < ownA p k t l x + ownM p k t l then bagN p k t (l + 1) + r
    else 2 * bagN p k t (l + 1) + r

theorem subStart_succ (t l x : ℕ) :
    subStart p k t (l + 1) x = subStart p k t l (x / 2) +
      if x % 2 = 0 then ownA p k t l (x / 2)
      else ownA p k t l (x / 2) + bagN p k t (l + 1) + ownM p k t l := rfl

/-- The descent's invariant after `j` steps: the subtree start is right while searching, the
    level is `j`, and once done the inverse recovers `w`. -/
def DInv (t w j : ℕ) (d : DState) : Prop :=
  d.st ≤ w ∧ (d.done = false → d.st = subStart p k t d.cl d.cx ∧ d.cl ≤ k ∧ d.cl = j) ∧
    (d.done = true → invSpec p k t d.cl d.cx (w - d.st) = w)

variable {p k}

theorem invSpec_lt_A {t l x r : ℕ} (h : r < ownA p k t l x) :
    invSpec p k t l x r = subStart p k t l x + r := by
  rw [invSpec, ite_eq_left h]

theorem invSpec_lt_AM {t l x r : ℕ} (h1 : ¬r < ownA p k t l x)
    (h2 : r < ownA p k t l x + ownM p k t l) :
    invSpec p k t l x r = subStart p k t l x + (bagN p k t (l + 1) + r) := by
  rw [invSpec, ite_eq_right h1, ite_eq_left h2]

theorem invSpec_ge {t l x r : ℕ} (h1 : ¬r < ownA p k t l x)
    (h2 : ¬r < ownA p k t l x + ownM p k t l) :
    invSpec p k t l x r = subStart p k t l x + (2 * bagN p k t (l + 1) + r) := by
  rw [invSpec, ite_eq_right h1, ite_eq_right h2]

theorem invSpec_L0 {t l x r : ℕ} (hL : bagN p k t (l + 1) = 0) :
    invSpec p k t l x r = subStart p k t l x + r := by
  unfold invSpec; rw [hL]; split_ifs <;> omega

theorem dInv_move {t w j : ℕ} {d : DState} (hd : d.done = false) (h : DInv p k t w j d)
    (hL : bagN p k t (d.cl + 1) ≠ 0) :
    DInv p k t w (j + 1) (descMove w (bagN p k t (d.cl + 1)) (ownA p k t d.cl d.cx)
      (ownM p k t d.cl) d) := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨hs, hcl, hj⟩ := h2 hd
  have hk : d.cl + 1 ≤ k := by
    by_contra hc; exact hL (bagN_of_lt p k (by omega))
  set L := bagN p k t (d.cl + 1)
  set a := ownA p k t d.cl d.cx
  set m := ownM p k t d.cl
  unfold descMove
  by_cases c1 : w - d.st < a
  · simp only [c1, ↓reduceIte]
    unfold DInv; dsimp only
    refine ⟨h1, fun h ↦ by simp at h, fun _ ↦ ?_⟩
    rw [invSpec_lt_A c1, ← hs]; omega
  by_cases c2 : w - d.st < a + L
  · simp only [c1, c2, ↓reduceIte]
    unfold DInv; dsimp only
    refine ⟨by omega, fun _ ↦ ⟨?_, hk, by omega⟩, fun h ↦ by simp at h⟩
    show d.st + a = subStart p k t (d.cl + 1) (2 * d.cx)
    rw [subStart_succ, ite_eq_left (by omega), show 2 * d.cx / 2 = d.cx by omega, hs]
  by_cases c3 : w - d.st < a + L + m
  · simp only [c1, c2, c3, ↓reduceIte]
    unfold DInv; dsimp only
    refine ⟨by omega, fun h ↦ by simp at h, fun _ ↦ ?_⟩
    show invSpec p k t d.cl d.cx (w - (d.st + L)) = w
    rw [invSpec_lt_AM (by omega) (by omega), ← hs]; omega
  by_cases c4 : w - d.st < a + 2 * L + m
  · simp only [c1, c2, c3, c4, ↓reduceIte]
    unfold DInv; dsimp only
    refine ⟨by omega, fun _ ↦ ⟨?_, hk, by omega⟩, fun h ↦ by simp at h⟩
    show d.st + (a + L + m) = subStart p k t (d.cl + 1) (2 * d.cx + 1)
    rw [subStart_succ, ite_eq_right (by omega), show (2 * d.cx + 1) / 2 = d.cx by omega, hs]
  · simp only [c1, c2, c3, c4, ↓reduceIte]
    unfold DInv; dsimp only
    refine ⟨by omega, fun h ↦ by simp at h, fun _ ↦ ?_⟩
    show invSpec p k t d.cl d.cx (w - (d.st + 2 * L)) = w
    rw [invSpec_ge (by omega) (by omega), ← hs]; omega

theorem dInv_step {t w j : ℕ} {d : DState} (h : DInv p k t w j d) :
    DInv p k t w (j + 1) (descStep p k t w d) := by
  unfold descStep
  cases hd : d.done
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hL : bagN p k t (d.cl + 1) = 0
    · simp only [hL, ↓reduceIte]
      unfold DInv; dsimp only
      obtain ⟨h1, h2, -⟩ := h
      obtain ⟨hs, -, -⟩ := h2 hd
      refine ⟨h1, fun h ↦ by simp at h, fun _ ↦ ?_⟩
      rw [invSpec_L0 hL, ← hs]; omega
    · simp only [hL, ↓reduceIte]
      exact dInv_move hd h hL
  · simp only [↓reduceIte]
    obtain ⟨h1, -, h3⟩ := h
    exact ⟨h1, fun h ↦ by rw [hd] at h; simp at h, h3⟩

theorem dInv_iter (t w : ℕ) : ∀ j, DInv p k t w j ((descStep p k t w)^[j] DState.init)
  | 0 => ⟨Nat.zero_le _, fun _ ↦ ⟨rfl, Nat.zero_le _, rfl⟩, fun h ↦ by simp [DState.init] at h⟩
  | j + 1 => by rw [Function.iterate_succ_apply']; exact dInv_step (dInv_iter t w j)

/-- The inverse undoes the oracle, for every wire. -/
theorem invSpec_placeSpec (t w : ℕ) :
    invSpec p k t (placeSpec p k t w).1 (placeSpec p k t w).2.1 (placeSpec p k t w).2.2 = w := by
  obtain ⟨-, h2, h3⟩ := dInv_iter (p := p) (k := k) t w (k + 1)
  cases hd : ((descStep p k t w)^[k + 1] DState.init).done
  · obtain ⟨-, h1, h2⟩ := h2 hd; omega
  · exact h3 hd

end BagPlace

end Uniform

end
