module
/-
  # One Stage of the Bag Tree: the Cores' Costs as One Polynomial

  Every core program of the union costs at most `stageK Fc · (65 (k + 1))^stageE Fd`, where
  `Fc`, `Fd` are the constants of the separator family's depth program (`Gc = Fc (SS k + 1)^Fd`
  bounds it at each level's inputs).
-/

public import AKS.Uniform.BagStageCost3

@[expose] public section

namespace Uniform

namespace BagStage

open BagPlace

/-- The degree. -/
def stageE (Fd : ℕ) : ℕ := 2 * Fd + 16

/-- The constant in front of `(65 (k + 1))^stageE`. -/
def stageK (Fc : ℕ) : ℕ := 4 * seiferasPlaceC + 10 ^ 18 + 10 ^ 8 * (Fc + 2) ^ 2 + Fc

/-- The inner depth program's bound at the level inputs. -/
def stageGc (Fc Fd k : ℕ) : ℕ := Fc * (SS k + 1) ^ Fd

section Units

variable {k Fd : ℕ}

theorem pw {V a b : ℕ} (hV : 1 ≤ V) (h : a ≤ b) : V ^ a ≤ V ^ b := Nat.pow_le_pow_right hV h

theorem V_ge (k : ℕ) : 65 ≤ 65 * (k + 1) := by omega

theorem sc_le_V {S V : ℕ} (h : S + 1 ≤ V) : smallCost S ≤ 10 ^ 6 * V ^ 2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)

theorem ipow_le_V {S V : ℕ} (hV : 65 ≤ V) (h : S + 1 ≤ V) : ipowCost S ≤ 5 * 10 ^ 6 * V ^ 3 := by
  have hs := sc_le_V h
  have h1 : S * (smallCost S + 1 + 1) ≤ V * (10 ^ 6 * V ^ 2 + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e : V * (10 ^ 6 * V ^ 2 + 2) = 10 ^ 6 * V ^ 3 + 2 * V := by ring
  have h2 : V ≤ V ^ 2 := by nlinarith
  have h3 : V ^ 2 ≤ V ^ 3 := pw (by omega) (by omega)
  unfold ipowCost
  omega

theorem lvlCost_le_V : lvlCost k ≤ 2 * 10 ^ 16 * (65 * (k + 1)) ^ 8 := by
  obtain ⟨V, hVd⟩ : ∃ V, V = 65 * (k + 1) := ⟨_, rfl⟩
  rw [← hVd]
  have hV : 65 ≤ V := by omega
  have hS : SS k + 1 ≤ V := by unfold SS; omega
  have hi := ipow_le_V hV hS
  have hs := sc_le_V hS
  have a : (k + 1) ^ 8 ≤ V ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have b : V ^ 2 ≤ V ^ 8 := pw (by omega) (by omega)
  have c : V ^ 3 ≤ V ^ 8 := pw (by omega) (by omega)
  have d : 1 ≤ V ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold lvlCost capNumCost capDenCost
  omega

theorem Gc_le_V (Fc : ℕ) : stageGc Fc Fd k ≤ Fc * (65 * (k + 1)) ^ Fd :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold SS; omega) _)

theorem depthS_le_V (Fc : ℕ) :
    depthS k (stageGc Fc Fd k) + 1 ≤ (Fc + 2) * (65 * (k + 1)) ^ (Fd + 1) := by
  have g := Gc_le_V (Fd := Fd) (k := k) Fc
  obtain ⟨V, hVd⟩ : ∃ V, V = 65 * (k + 1) := ⟨_, rfl⟩
  rw [← hVd] at g ⊢
  have hV : 65 ≤ V := by omega
  have a : V ≤ V ^ (Fd + 1) := by
    calc V = V ^ 1 := (pow_one V).symm
      _ ≤ _ := pw (by omega) (by omega)
  have b : Fc * V ^ Fd ≤ Fc * V ^ (Fd + 1) := Nat.mul_le_mul_left _ (pw (by omega) (by omega))
  have e : (Fc + 2) * V ^ (Fd + 1) = Fc * V ^ (Fd + 1) + 2 * V ^ (Fd + 1) := by ring
  unfold depthS SS
  omega

theorem scD_le_V (Fc : ℕ) :
    smallCost (depthS k (stageGc Fc Fd k)) ≤
      10 ^ 6 * (Fc + 2) ^ 2 * (65 * (k + 1)) ^ (2 * Fd + 2) := by
  have h := Nat.pow_le_pow_left (depthS_le_V (Fd := Fd) (k := k) Fc) 2
  have e : ((Fc + 2) * (65 * (k + 1)) ^ (Fd + 1)) ^ 2 =
      (Fc + 2) ^ 2 * (65 * (k + 1)) ^ (2 * Fd + 2) := by ring
  unfold smallCost
  rw [e] at h
  have := Nat.mul_le_mul_left (10 ^ 6) h
  rw [← Nat.mul_assoc] at this
  exact this

end Units

variable {k Fc Fd : ℕ}

/-- The unit `(65 (k + 1))^stageE`. -/
abbrev stageP (Fd k : ℕ) : ℕ := (65 * (k + 1)) ^ stageE Fd

theorem le_stageP {a : ℕ} (h : a ≤ stageE Fd) : (65 * (k + 1)) ^ a ≤ stageP Fd k :=
  pw (by omega) h

theorem k_le_stageP {a : ℕ} (h : a ≤ stageE Fd) : (k + 1) ^ a ≤ stageP Fd k :=
  (Nat.pow_le_pow_left (by omega) a).trans (le_stageP h)

theorem one_le_stageP : 1 ≤ stageP Fd k := Nat.one_le_pow _ _ (by omega)

theorem sc_le_stageP {S : ℕ} (h : S + 1 ≤ 65 * (k + 1)) : smallCost S ≤ 10 ^ 6 * stageP Fd k :=
  (sc_le_V h).trans (Nat.mul_le_mul_left _ (le_stageP (by unfold stageE; omega)))

theorem placeS_succ_le (k : ℕ) : placeS k + 1 ≤ 65 * (k + 1) := by unfold placeS; omega

theorem SS_succ_le (k : ℕ) : SS k + 1 ≤ 65 * (k + 1) := by unfold SS; omega

theorem partCore_le {t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) :
    partCore.cost [k, t, w] ≤ stageK Fc * stageP Fd k := by
  have c := partCore_cost ht hw
  have a := k_le_stageP (Fd := Fd) (k := k) (a := 15) (by unfold stageE; omega)
  have b := k_le_stageP (Fd := Fd) (k := k) (a := 8) (by unfold stageE; omega)
  have d : (k + 3) ^ 3 ≤ stageP Fd k :=
    (Nat.pow_le_pow_left (by omega : k + 3 ≤ 65 * (k + 1)) 3).trans
      (le_stageP (by unfold stageE; omega))
  have s := sc_le_stageP (Fd := Fd) (placeS_succ_le k)
  have p1 := one_le_stageP (Fd := Fd) (k := k)
  have m1 := Nat.mul_le_mul_left seiferasPlaceC a
  have m2 := Nat.mul_le_mul_left (10 ^ 16) b
  have e : stageK Fc * stageP Fd k = 4 * seiferasPlaceC * stageP Fd k + 10 ^ 18 * stageP Fd k +
      (10 ^ 8 * (Fc + 2) ^ 2 + Fc) * stageP Fd k := by unfold stageK; ring
  have e2 : 4 * seiferasPlaceC * stageP Fd k = 4 * (seiferasPlaceC * stageP Fd k) := by ring
  omega

theorem rank_le {t w : ℕ} (ht : t ≤ 3 * k + 3) (hw : w < 2 ^ k) :
    seiferasRankProg.cost [k, t, w] ≤ stageK Fc * stageP Fd k := by
  have c := seiferasRankProg_cost ht hw
  have a := Nat.mul_le_mul_left seiferasPlaceC
    (k_le_stageP (Fd := Fd) (k := k) (a := 15) (by unfold stageE; omega))
  have e : stageK Fc * stageP Fd k = seiferasPlaceC * stageP Fd k +
      (3 * seiferasPlaceC + 10 ^ 18 + 10 ^ 8 * (Fc + 2) ^ 2 + Fc) * stageP Fd k := by
    unfold stageK; ring
  omega

theorem embCore_le {t j a : ℕ} (ht : t ≤ 3 * k + 3) (hj : j < count k) (ha : a < 2 ^ k) :
    embCore.cost [k, t, j, a] ≤ stageK Fc * stageP Fd k := by
  have c := embCore_cost ht hj ha
  have a := Nat.mul_le_mul_left seiferasPlaceC
    (k_le_stageP (Fd := Fd) (k := k) (a := 15) (by unfold stageE; omega))
  have d : (k + 3) ^ 3 ≤ stageP Fd k :=
    (Nat.pow_le_pow_left (by omega : k + 3 ≤ 65 * (k + 1)) 3).trans
      (le_stageP (by unfold stageE; omega))
  have s := sc_le_stageP (Fd := Fd) (placeS_succ_le k)
  have p1 := one_le_stageP (Fd := Fd) (k := k)
  have e : stageK Fc * stageP Fd k = seiferasPlaceC * stageP Fd k + 10 ^ 18 * stageP Fd k +
      (3 * seiferasPlaceC + 10 ^ 8 * (Fc + 2) ^ 2 + Fc) * stageP Fd k := by unfold stageK; ring
  omega

theorem lvlCost_le_stageP : lvlCost k ≤ 2 * 10 ^ 16 * stageP Fd k :=
  lvlCost_le_V.trans (Nat.mul_le_mul_left _ (le_stageP (by unfold stageE; omega)))

theorem depthCost_le : depthCost k (stageGc Fc Fd k) ≤ stageK Fc * stageP Fd k := by
  have l0 := lvlCost_le_V (k := k)
  have g0 := Gc_le_V (Fd := Fd) (k := k) Fc
  have s0 := scD_le_V (Fd := Fd) (k := k) Fc
  have hP : stageP Fd k = (65 * (k + 1)) ^ stageE Fd := rfl
  obtain ⟨V, hVd⟩ : ∃ V, V = 65 * (k + 1) := ⟨_, rfl⟩
  rw [← hVd] at l0 g0 s0 hP
  have hV : 65 ≤ V := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = V ^ (2 * Fd + 8) := ⟨_, rfl⟩
  have l1 : lvlCost k ≤ 2 * 10 ^ 16 * Q :=
    l0.trans (Nat.mul_le_mul_left _ (by rw [hQ]; exact pw (by omega) (by omega)))
  have g1 : stageGc Fc Fd k ≤ Fc * Q :=
    g0.trans (Nat.mul_le_mul_left _ (by rw [hQ]; exact pw (by omega) (by omega)))
  have s1 : smallCost (depthS k (stageGc Fc Fd k)) ≤ 10 ^ 6 * (Fc + 2) ^ 2 * Q :=
    s0.trans (Nat.mul_le_mul_left _ (by rw [hQ]; exact pw (by omega) (by omega)))
  have q1 : 1 ≤ Q := by rw [hQ]; exact Nat.one_le_pow _ _ (by omega)
  set M := 6 * 10 ^ 16 + Fc + 2 * 10 ^ 7 * (Fc + 2) ^ 2 + 11
  have inner : 3 * lvlCost k + stageGc Fc Fd k + 20 * smallCost (depthS k (stageGc Fc Fd k)) + 11
      ≤ M * Q := by
    have e : M * Q = 6 * 10 ^ 16 * Q + Fc * Q + 20 * (10 ^ 6 * (Fc + 2) ^ 2 * Q) + 11 * Q := by
      simp only [M]; ring
    omega
  have h1 : (k + 1) * (M * Q) ≤ M * stageP Fd k := by
    have : (k + 1) * Q ≤ V ^ (2 * Fd + 9) := by
      rw [pow_succ, hQ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have e : (k + 1) * (M * Q) = M * ((k + 1) * Q) := by ring
    rw [e, hP]
    exact Nat.mul_le_mul_left _ (this.trans (pw (by omega) (by unfold stageE; omega)))
  have h2 : (k + 1) * (3 * lvlCost k + stageGc Fc Fd k +
      20 * smallCost (depthS k (stageGc Fc Fd k)) + 11) ≤ (k + 1) * (M * Q) :=
    Nat.mul_le_mul_left _ inner
  have s2 : smallCost (depthS k (stageGc Fc Fd k)) ≤ 10 ^ 6 * (Fc + 2) ^ 2 * stageP Fd k :=
    s1.trans (Nat.mul_le_mul_left _ (by rw [hQ, hP]; exact pw (by omega) (by unfold stageE; omega)))
  have p1 := one_le_stageP (Fd := Fd) (k := k)
  have hK : M + 3 * (10 ^ 6 * (Fc + 2) ^ 2) + 3 ≤ stageK Fc := by
    simp only [M, stageK]; omega
  have hK' := Nat.mul_le_mul_right (stageP Fd k) hK
  have e : (M + 3 * (10 ^ 6 * (Fc + 2) ^ 2) + 3) * stageP Fd k =
      M * stageP Fd k + 3 * (10 ^ 6 * (Fc + 2) ^ 2 * stageP Fd k) + 3 * stageP Fd k := by ring
  unfold depthCost
  omega

end BagStage

end Uniform

end
