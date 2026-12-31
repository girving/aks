module
/-
  # The Finishing Sort as a Uniform Family

  After the last stage, `finishAt` (`AKS/Bags/Network.lean`) runs bitonic sort on the registers
  of every subtree rooted at level `k − 3`. At `seiferasParams` the final placement has nothing
  above level `k − 3`, so these subtrees tile the wires in order, `8` wires each: subtree `x`
  holds `[8x, 8x + 8)` (checked in Rust, `rust/bag-subtree.rs`, `k = 10 … 20`). So the parts
  are blocks of `finS k = 2^(min 3 k)` consecutive wires (`8` once `3 ≤ k`): wire `w` lies in
  part `w / finS k` at position `w % finS k`.

  `finishParts k`: these blocks as `Parts`; `finishSpec`: the union of `bitonicUniform` on them,
  with programs on `[k]`; `finishFamily`: the finishing sort as a uniform family indexed by `k`,
  with `6` layers. `AKS/Uniform/FinishEquiv.lean` relates it to `finishAt`.
-/

public import AKS.Uniform.BitonicFamily
public import AKS.Uniform.UnionCost
public import AKS.Uniform.ExprBound

@[expose] public section

namespace Uniform

/-- The size of the finishing sort's blocks: `8`, or all `2^k` wires when `k < 3`. -/
def finS (k : ℕ) : ℕ := 2 ^ min 3 k

theorem finS_pos (k : ℕ) : 0 < finS k := Nat.pow_pos (by norm_num)

theorem finS_mul (k : ℕ) : finS k * 2 ^ (k - 3) = 2 ^ k := by
  rw [finS, ← pow_add]; congr 1; omega

theorem finS_eq (k : ℕ) (hk : 3 ≤ k) : finS k = 8 := by
  rw [finS, Nat.min_eq_left hk]; rfl

theorem finS_emb_lt (k j : ℕ) (a : Fin (finS k)) :
    finS k * (j % 2 ^ (k - 3)) + a.val < 2 ^ k := by
  have h1 := Nat.mod_lt j (Nat.pow_pos (n := k - 3) (show 0 < 2 by norm_num))
  have h2 : finS k * (j % 2 ^ (k - 3) + 1) ≤ finS k * 2 ^ (k - 3) := Nat.mul_le_mul_left _ h1
  rw [Nat.mul_add, Nat.mul_one, finS_mul] at h2
  have := a.isLt
  omega

/-- Block `j` of the finishing sort: wires `[finS k · j, finS k · (j + 1))`, for `j` below the
    number of blocks `2^(k − 3)` (other `j` are reduced mod `2^(k − 3)`). -/
def finishEmb (k j : ℕ) : Fin (finS k) ↪o Fin (2 ^ k) :=
  OrderEmbedding.ofStrictMono (fun a ↦ ⟨finS k * (j % 2 ^ (k - 3)) + a.val, finS_emb_lt k j a⟩)
    fun a b h ↦ by
      show finS k * (j % 2 ^ (k - 3)) + a.val < finS k * (j % 2 ^ (k - 3)) + b.val
      have := Fin.lt_def.mp h
      omega

theorem finishEmb_val (k j : ℕ) (a : Fin (finS k)) :
    (finishEmb k j a).val = finS k * (j % 2 ^ (k - 3)) + a.val := rfl

/-- The finishing sort's blocks as parts. -/
def finishParts (k : ℕ) : Parts (2 ^ k) (fun _ ↦ finS k) where
  count := 2 ^ (k - 3)
  emb := finishEmb k
  locate w := some ⟨w.val / finS k, ⟨w.val % finS k, Nat.mod_lt _ (finS_pos k)⟩⟩
  locate_emb j a hj := by
    have h1 : (finS k * j + a.val) / finS k = j := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (finS_pos k), Nat.div_eq_of_lt a.isLt, Nat.zero_add]
    have h2 : (finS k * j + a.val) % finS k = a.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
    refine congrArg some (Sigma.ext ?_ (heq_of_eq (Fin.ext ?_)))
    · show (finS k * (j % 2 ^ (k - 3)) + a.val) / finS k = j
      rw [Nat.mod_eq_of_lt hj, h1]
    · show (finS k * (j % 2 ^ (k - 3)) + a.val) % finS k = a.val
      rw [Nat.mod_eq_of_lt hj, h2]
  emb_locate w j a h := by
    simp only [Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain rfl := eq_of_heq h2
    have hlt : w.val / finS k < 2 ^ (k - 3) := by
      rw [Nat.div_lt_iff_lt_mul (finS_pos k), Nat.mul_comm, finS_mul]
      exact w.isLt
    refine ⟨hlt, Fin.ext ?_⟩
    rw [finishEmb_val, Nat.mod_eq_of_lt hlt]
    exact Nat.div_add_mod _ _

theorem finishParts_count (k : ℕ) : (finishParts k).count = 2 ^ (k - 3) := rfl

theorem finishParts_emb (k j : ℕ) : (finishParts k).emb j = finishEmb k j := rfl

/-! **Programs on `[k]`** -/

/-- `finS k` from register `0` holding `k`: `1 + [0 < k] + 2 [1 < k] + 4 [2 < k]`. -/
def finSE : Expr :=
  .add (.add (.add (.lit 1) (.lt (.lit 0) (.reg 0))) (.mul (.lit 2) (.lt (.lit 1) (.reg 0))))
    (.mul (.mul (.lit 2) (.lit 2)) (.lt (.lit 2) (.reg 0)))

theorem finSE_val (s : Store) : finSE.val s = finS (s 0) := by
  obtain ⟨k, hk⟩ : ∃ k, s 0 = k := ⟨_, rfl⟩
  simp only [finSE, Expr.val, finS, hk]
  rcases k with _ | _ | _ | k <;> simp

/-- The part of wire `w`, plus one, on `[k, w]`. -/
def finishPartP : Prog := .set 0 (.add (.div (.reg 1) finSE) (.lit 1))

/-- The position of wire `w` in its part, on `[k, w]`. -/
def finishPosP : Prog := .set 0 (.mod (.reg 1) finSE)

/-- The inner parameter `finS k` of every part, on `[k, j, r]`. -/
def finishEncP : Prog := .set 0 finSE

/-- The wire at position `a` of part `j`, on `[k, j, a]`. -/
def finishEmbP : Prog := .set 0 (.add (.mul finSE (.reg 1)) (.reg 2))

/-- The number of layers, `6`. -/
def finishDepthP : Prog := .set 0 (.add (.add (.lit 2) (.lit 2)) (.lit 2))

theorem set_eval (e : Expr) (xs : List ℕ) : (Prog.set 0 e).eval xs = e.val (Store.ofList xs) := by
  simp [Prog.eval]

/-- A one-assignment program of a small expression costs at most `10^7 (b + 1)^2`. -/
theorem set0_cost_le (e : Expr) (hn : e.nodes ≤ 100) (hl : e.maxLit ≤ 2) (xs ys : List ℕ)
    (h : ∀ x ∈ xs, x ∈ ys) :
    (Prog.set 0 e).cost xs ≤ 10 ^ 7 * ((maxIn ys).size + 1) ^ 2 := by
  set B := (maxIn ys).size
  have hs : ∀ i, Store.ofList xs i < 2 ^ (B + 2) := ofList_lt fun x hx ↦
    (Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by norm_num)
      ((size_le_maxIn (h x hx)).trans (Nat.le_add_right _ _)))
  have hc := Expr.cost_le_small (by omega) hs e hn hl
  show e.cost _ + 1 ≤ _
  have : (B + 2 + 1) ^ 2 ≤ 9 * (B + 1) ^ 2 := by
    have := Nat.pow_le_pow_left (show B + 2 + 1 ≤ 3 * (B + 1) by omega) 2
    rwa [mul_pow] at this
  have : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

/-- The finishing sort as a union of `bitonicUniform` on blocks of `finS k` wires. -/
def finishSpec : UnionSpec (fun k : ℕ ↦ 2 ^ k) (fun k ↦ [k]) (fun n : ℕ ↦ n) (fun n ↦ [n]) where
  q k _ := finS k
  parts := finishParts
  D _ := 6
  k := 1
  k' := 1
  hk _ := rfl
  hk' _ := rfl
  partP := finishPartP
  posP := finishPosP
  encP := finishEncP
  embP := finishEmbP
  depthP := finishDepthP
  c := 10 ^ 7
  d := 2
  part_eval k w := by
    rw [finishPartP, set_eval]
    simp [Expr.val, finSE_val, Store.ofList, finishParts]
  pos_eval k w x h := by
    simp only [finishParts, Option.some.injEq] at h
    subst h
    rw [finishPosP, set_eval]
    simp [Expr.val, finSE_val, Store.ofList]
  enc_eval k j _ r hr := by
    obtain rfl : r = 0 := by omega
    rw [finishEncP, set_eval, finSE_val]
    rfl
  emb_eval k j a hj := by
    rw [finishEmbP, set_eval]
    simp only [Expr.val, finSE_val]
    show finS k * j + a.val = finS k * (j % 2 ^ (k - 3)) + a.val
    rw [finishParts_count] at hj
    rw [Nat.mod_eq_of_lt hj]
  depth_eval _ := rfl
  cost_le := fun P hP k xs ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    have hsub : ∀ x ∈ [k] ++ xs, x ∈ 2 ^ k :: ([k] ++ xs) := fun x hx ↦ List.mem_cons_of_mem _ hx
    rcases hP with rfl | rfl | rfl | rfl | rfl <;>
      exact set0_cost_le _ (by decide) (by decide) _ _ hsub

theorem finish_length_le (k n : ℕ) (hn : n = finS k) :
    ((bitonicLayered (Nat.clog 2 n)).restrict n (bitonic_le_wires n)).layers.length ≤ 6 := by
  subst hn
  simp only [Layered.restrict, List.length_map, bitonicLayered_length, finS]
  rw [Nat.clog_pow _ _ (by norm_num)]
  obtain ⟨m, hm, hm3⟩ : ∃ m, min 3 k = m ∧ m ≤ 3 := ⟨_, rfl, Nat.min_le_left _ _⟩
  rw [hm]
  have : m * (m + 1) ≤ 3 * 4 := Nat.mul_le_mul hm3 (by omega)
  unfold tri
  omega

/-- The finishing sort on `2^k` wires: bitonic sort on every block of `finS k` wires. -/
def finishLayered (k : ℕ) : Layered (2 ^ k) :=
  finishSpec.net (N' := fun n ↦ (bitonicLayered (Nat.clog 2 n)).restrict n (bitonic_le_wires n)) k

theorem finishLayered_length (k : ℕ) : (finishLayered k).layers.length = 6 := by
  simp [finishLayered, UnionSpec.net, Parts.union, finishSpec]

/-- The finishing sort as a uniform family indexed by `k`, on parameters `[k]`. -/
def finishFamily : Family (fun k : ℕ ↦ 2 ^ k) finishLayered (fun k ↦ [k]) :=
  finishSpec.family bitonicUniform fun k _ _ ↦ finish_length_le k _ rfl

theorem finishFamily_c : finishFamily.c = unionC (10 ^ 7) 2 6419 3 1 1 := rfl

theorem finishFamily_d : finishFamily.d = 12 := rfl

end Uniform

end
