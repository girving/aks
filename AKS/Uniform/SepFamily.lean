module
/-
  # LPS Block Separators as a Uniform Family

  `sepFamily P c a l hl T`: the LPS block network `LPS.sepNet P hpq T R c hR a l`
  (`AKS/Separator/LPSSep.lean`), for fixed primes `P`, rounds `T`, sorter size `2^c` and merger
  shapes `a`, `l`, as a uniform family indexed by `SepParams P c a`: a prime `q ≡ 5 mod 8`
  different from the degrees and a row count `R`, with parameters `[q, R]`.

  Each round is a union over the blocks (`blockParts`) of the sorter family (round `0`) or the
  merger family (round `t + 1`), located and embedded by the LPS routing programs
  (`AKS/Uniform/BlockProgs.lean`); the rounds are appended one after another.
  `sepFamily_equiv`: the family's networks are `LPS.sepNet` up to swapping comparators on
  disjoint wires. `sepFamily_c`, `sepFamily_d`: its cost constants.
-/

public import AKS.Uniform.BlockCost
public import AKS.Uniform.SorterFamily
public import AKS.Uniform.RunsFamily
public import AKS.Uniform.UnionCost
public import AKS.Uniform.CommuteUnion
public import AKS.Separator.LPSSep

@[expose] public section

namespace Uniform

open LPS

/-- The data of `LPS.sepNet` that varies with the size: a prime `q ≡ 5 mod 8` different from the
    degrees and `R` rows, small enough for the sorter and the mergers. -/
structure SepParams (P : Primes) (c : ℕ) (a : ℕ → ℕ) where
  q : ℕ
  R : ℕ
  prime : Fact q.Prime
  h5 : q % 8 = 5
  hpq : ∀ t, P.p t ≠ q
  hR : R ≤ 2 ^ c
  ha : ∀ t, R ≤ (P.p t + 1) * 2 ^ a t

variable (P : Primes) (c : ℕ) (a l : ℕ → ℕ) (hl : ∀ t, P.p t + 1 ≤ 2 ^ l t)

instance (i : SepParams P c a) : Fact i.q.Prime := i.prime

/-- The rerouting of round `s`. -/
def sepU (i : SepParams P c a) (s : ℕ) : Fin i.R → Equiv.Perm (Fin (i.q + 1)) :=
  route (lpsPerm P.p P.hp P.hp4 i.hpq) s

theorem lt_two_pow_of_le {x K : ℕ} (h : x ≤ K) : x < 2 ^ K :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) h)

/-! **Round `0`: sorting every block** -/

/-- A bound on the bit lengths of round `0`'s literals. -/
def sorterK : ℕ := c + tri c + 1

/-- Round `0` as a union of block sorters. -/
def sorterSpec : UnionSpec (fun i : SepParams P c a ↦ i.R * (i.q + 1)) (fun i ↦ [i.q, i.R])
    (fun p : SorterParams ↦ p.R) (fun p ↦ [2 ^ p.c] ++ [p.R]) where
  q i _ := ⟨i.R, c, i.hR⟩
  parts i := blockParts i.q i.R (sepU P c a i 0)
  D _ := tri c
  k := 2
  k' := 2
  hk _ := rfl
  hk' _ := rfl
  partP := blockPartP P.p 0
  posP := blockPosP
  encP := selProg [some (2 ^ c), none]
  embP := blockEmbP P.p 0
  depthP := .set 0 (.lit (tri c))
  c := blockC P.p 0 2 * (sorterK c + 1) ^ 3
  d := 3
  part_eval i w := blockPartP_eval P.p P.hp P.hp4 i.hpq i.h5 0 w
  pos_eval i w x h := blockPosP_eval _ w x h
  enc_eval i j _ r hr := selProg_eval _ i.q i.R j r hr
  emb_eval i j b _ := blockEmbP_eval P.p P.hp P.hp4 i.hpq i.h5 0 j b
  depth_eval _ := rfl
  cost_le := fun _ hQ i xs ↦ block_cost_le P.p P.hp P.hp4 i.hpq i.h5 0 _ _ _
    (by unfold sorterK; omega)
    (fun x hx ↦ by
      simp only [List.mem_cons, Option.some.injEq, reduceCtorEq, List.not_mem_nil, or_false]
        at hx
      subst hx
      exact Nat.pow_lt_pow_right (by norm_num) (by unfold sorterK; omega))
    (lt_two_pow_of_le (by unfold sorterK; omega)) _ hQ xs

/-- Round `0` as a uniform family. -/
def sorterRound :
    Family (fun i : SepParams P c a ↦ i.R * (i.q + 1))
      ((sorterSpec P c a).net (N' := fun p : SorterParams ↦ (bitonicLayered p.c).restrict p.R p.hR))
      (fun i ↦ [i.q, i.R]) :=
  (sorterSpec P c a).family sorterFamily fun _ _ _ ↦ le_of_eq (by
    simp [sorterSpec, Layered.restrict, bitonicLayered_length])

/-! **Round `t + 1`: merging every block** -/

/-- A bound on the bit lengths of round `t + 1`'s literals. -/
def mergerK (t : ℕ) : ℕ := t + P.p t + 2 * (a t + l t) + tri (a t + l t) + 3

/-- Round `t + 1` as a union of run mergers. -/
def mergerSpec (t : ℕ) : UnionSpec (fun i : SepParams P c a ↦ i.R * (i.q + 1))
    (fun i ↦ [i.q, i.R]) (fun p : MergerParams ↦ p.R)
    (fun p ↦ [p.D, p.R, p.a, p.l, 2 ^ (p.a + p.l)]) where
  q i _ := ⟨P.p t + 1, i.R, a t, l t, hl t, i.ha t⟩
  parts i := blockParts i.q i.R (sepU P c a i (t + 1))
  D _ := tri (a t + l t) - tri (a t)
  k := 2
  k' := 5
  hk _ := rfl
  hk' _ := rfl
  partP := blockPartP P.p (t + 1)
  posP := blockPosP
  encP := selProg [some (P.p t + 1), none, some (a t), some (l t), some (2 ^ (a t + l t))]
  embP := blockEmbP P.p (t + 1)
  depthP := .set 0 (.lit (tri (a t + l t) - tri (a t)))
  c := blockC P.p (t + 1) 5 * (mergerK P a l t + 1) ^ 3
  d := 3
  part_eval i w := blockPartP_eval P.p P.hp P.hp4 i.hpq i.h5 (t + 1) w
  pos_eval i w x h := blockPosP_eval _ w x h
  enc_eval i j _ r hr := selProg_eval _ i.q i.R j r hr
  emb_eval i j b _ := blockEmbP_eval P.p P.hp P.hp4 i.hpq i.h5 (t + 1) j b
  depth_eval _ := rfl
  cost_le := fun _ hQ i xs ↦ block_cost_le P.p P.hp P.hp4 i.hpq i.h5 (t + 1) _ _ _
    (by unfold mergerK; omega)
    (fun x hx ↦ by
      simp only [List.mem_cons, Option.some.injEq, reduceCtorEq, List.not_mem_nil, or_false,
        false_or] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact lt_two_pow_of_le (by unfold mergerK; omega)
      · exact lt_two_pow_of_le (by unfold mergerK; omega)
      · exact lt_two_pow_of_le (by unfold mergerK; omega)
      · exact Nat.pow_lt_pow_right (by norm_num) (by unfold mergerK; omega))
    (lt_two_pow_of_le ((Nat.sub_le _ _).trans (by unfold mergerK; omega))) _ hQ xs

/-- Round `t + 1` as a uniform family. -/
def mergerRound (t : ℕ) :
    Family (fun i : SepParams P c a ↦ i.R * (i.q + 1))
      ((mergerSpec P c a l hl t).net (N' := fun p : MergerParams ↦ mergerLayered p.D p.R p.a p.l))
      (fun i ↦ [i.q, i.R]) :=
  (mergerSpec P c a l hl t).family mergerFamily fun _ _ _ ↦ le_of_eq (mergerLayered_length _ _ _ _)

/-! **All rounds** -/

/-- The first `T + 1` rounds as layered networks. -/
def sepLayered : (T : ℕ) → (i : SepParams P c a) → Layered (i.R * (i.q + 1))
  | 0 => (sorterSpec P c a).net (N' := fun p : SorterParams ↦ (bitonicLayered p.c).restrict p.R p.hR)
  | T + 1 => fun i ↦ (sepLayered T i).append
      ((mergerSpec P c a l hl T).net (N' := fun p : MergerParams ↦ mergerLayered p.D p.R p.a p.l) i)

/-- `LPS.sepNet` as a uniform family indexed by `SepParams`, with parameters `[q, R]`. -/
def sepFamily : (T : ℕ) →
    Family (fun i : SepParams P c a ↦ i.R * (i.q + 1)) (sepLayered P c a l hl T)
      (fun i ↦ [i.q, i.R])
  | 0 => sorterRound P c a
  | T + 1 => (sepFamily T).append (mergerRound P c a l hl T) 2 fun _ ↦ rfl

/-- The family's networks are `LPS.sepNet`, up to swapping comparators on disjoint wires. -/
theorem sepFamily_equiv (T : ℕ) (i : SepParams P c a) :
    NetEquiv (sepLayered P c a l hl T i).net (sepNet P i.hpq T i.R c i.hR a l) := by
  induction T with
  | zero =>
    exact blockParts_union_equiv (sepU P c a i 0) _ _
      (fun _ _ ↦ le_of_eq ((List.length_map _).trans (bitonicLayered_length c))) _
      fun _ _ ↦ sorterFamily_equiv ⟨i.R, c, i.hR⟩
  | succ T ih =>
    exact Layered.append_equiv ih (blockParts_union_equiv (sepU P c a i (T + 1)) _ _
      (fun _ _ ↦ le_of_eq (mergerLayered_length _ _ _ _)) _
      fun _ _ ↦ mergerFamily_equiv ⟨P.p T + 1, i.R, a T, l T, hl T, i.ha T⟩)

/-! **Cost constants** -/

/-- The family's cost constant. -/
def sepC : ℕ → ℕ
  | 0 => unionC (blockC P.p 0 2 * (sorterK c + 1) ^ 3) 3 sorterFamily.c sorterFamily.d 2 2
  | T + 1 => 4 * sepC T + 2 * unionC (blockC P.p (T + 1) 5 * (mergerK P a l T + 1) ^ 3) 3
      mergerC 5 2 5 + 2 * 2 + 16

/-- The family's degree. -/
def sepD : ℕ → ℕ
  | 0 => unionD 3 sorterFamily.d
  | T + 1 => max (max (sepD T) (unionD 3 5)) 1

theorem sepFamily_c (T : ℕ) : (sepFamily P c a l hl T).c = sepC P c a l T := by
  induction T with
  | zero => simp only [sepFamily, sepC, sorterRound, UnionSpec.family, sorterSpec]
  | succ T ih =>
    simp only [sepFamily, sepC, mergerRound, UnionSpec.family, Family.append, mergerSpec, ih,
      mergerFamily]

theorem sepFamily_d (T : ℕ) : (sepFamily P c a l hl T).d = sepD T := by
  induction T with
  | zero => simp only [sepFamily, sepD, sorterRound, UnionSpec.family, sorterSpec]
  | succ T ih =>
    simp only [sepFamily, sepD, mergerRound, UnionSpec.family, Family.append, mergerSpec, ih,
      mergerFamily]

theorem sepD_eq (T : ℕ) : sepD T = if T = 0 then 27 else 45 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [sepD, ih]
    split <;> rfl

end Uniform

end
