module
/-
  # Trial Division

  `trialDivision`: a `Prog` that decides primality by trying every divisor `2, …, p - 1`. Its cost
  is exponential in the bit length, so it is no `PrimalityProg`; it shows that the correctness
  half of `PrimalityProg` is satisfiable.
-/

public import AKS.Uniform.Lib
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace Uniform

/-- Register `0` := `1` if the input is prime, else `0`: `flag := (1 < p)`, then for each
    `m = 2, …, p - 1`, `flag := flag · (0 < p % m)`. -/
def trialDivision : Prog :=
  .seq (.set 1 (.lt (.lit 1) (.reg 0)))
    (.seq (.set 2 (.lit 2))
      (.seq (.loop (.sub (.reg 0) (.lit 2))
          (.seq (.set 1 (.mul (.reg 1) (.lt (.lit 0) (.mod (.reg 0) (.reg 2)))))
            (.set 2 (.add (.reg 2) (.lit 1)))))
        (.set 0 (.reg 1))))

/-- One trial division. -/
def trialStep (s : Store) : Store :=
  Function.update (Function.update s 1 (s 1 * if 0 < s 0 % s 2 then 1 else 0)) 2 (s 2 + 1)

theorem trialStep_body (s : Store) :
    ((Prog.seq (.set 1 (.mul (.reg 1) (.lt (.lit 0) (.mod (.reg 0) (.reg 2)))))
      (.set 2 (.add (.reg 2) (.lit 1)))).run s).1 = trialStep s := rfl

theorem trialStep_iter (s : Store) : ∀ j,
    (trialStep^[j] s) 0 = s 0 ∧ (trialStep^[j] s) 2 = s 2 + j ∧
      (trialStep^[j] s) 1 = s 1 * if ∀ m, s 2 ≤ m → m < s 2 + j → ¬m ∣ s 0 then 1 else 0
  | 0 => by
    have h : ∀ m, s 2 ≤ m → m < s 2 + 0 → ¬m ∣ s 0 := fun m h1 h2 ↦ absurd h2 (by omega)
    refine ⟨rfl, rfl, ?_⟩
    split
    · exact (Nat.mul_one _).symm
    · contradiction
  | j + 1 => by
    obtain ⟨h0, h2, h1⟩ := trialStep_iter s j
    rw [Function.iterate_succ_apply']
    refine ⟨by simp [trialStep, h0], by simp [trialStep, h2]; omega, ?_⟩
    simp only [trialStep, Function.update_of_ne (show (1 : ℕ) ≠ 2 by decide),
      Function.update_self, h0, h1, h2]
    have hiff : (∀ m, s 2 ≤ m → m < s 2 + (j + 1) → ¬m ∣ s 0) ↔
        (∀ m, s 2 ≤ m → m < s 2 + j → ¬m ∣ s 0) ∧ ¬(s 2 + j) ∣ s 0 := by
      constructor
      · intro h; exact ⟨fun m h1 h2 ↦ h m h1 (by omega), h _ (by omega) (by omega)⟩
      · rintro ⟨h, h'⟩ m h1 h2
        rcases Nat.lt_or_ge m (s 2 + j) with hm | hm
        · exact h m h1 hm
        · rwa [show m = s 2 + j by omega]
    have hmod : 0 < s 0 % (s 2 + j) ↔ ¬(s 2 + j) ∣ s 0 := by
      rw [Nat.dvd_iff_mod_eq_zero]; omega
    simp only [hiff, ← hmod]
    by_cases ha : ∀ m, s 2 ≤ m → m < s 2 + j → ¬m ∣ s 0 <;>
      by_cases hb : 0 < s 0 % (s 2 + j) <;> simp [ha, hb]

/-- The loop's result from a store holding `p`, `[1 < p]`, `2`. -/
theorem trial_final (p : ℕ) (s : Store) (h0 : s 0 = p) (h1 : s 1 = if 1 < p then 1 else 0)
    (h2 : s 2 = 2) : (trialStep^[p - 2] s) 1 = if p.Prime then 1 else 0 := by
  obtain ⟨-, -, h⟩ := trialStep_iter s (p - 2)
  rw [h, h0, h1, h2]
  rcases Nat.lt_or_ge p 2 with hp | hp
  · have : ¬p.Prime := fun h ↦ by have := h.two_le; omega
    simp [this, show ¬1 < p by omega]
  · rw [show 2 + (p - 2) = p by omega]
    by_cases h : p.Prime
    · have h' := (Nat.prime_def_lt'.mp h).2
      simp only [h, show 1 < p by omega, ↓reduceIte]
      split
      · rfl
      · contradiction
    · have : ¬∀ m, 2 ≤ m → m < p → ¬m ∣ p := fun h' ↦ h (Nat.prime_def_lt'.mpr ⟨hp, h'⟩)
      simp [h, this]

theorem trialDivision_eval (p : ℕ) : trialDivision.eval [p] = if p.Prime then 1 else 0 := by
  simp only [Prog.eval, trialDivision, Prog.run_seq, Prog.run_set, Prog.run_loop,
    Prog.iter_fst _ trialStep trialStep_body, Function.update_self, Expr.val]
  exact trial_final p _ (by simp [Store.ofList]) (by simp [Store.ofList]) (by simp)

end Uniform

end
