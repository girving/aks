module
/-
  # Coarse-to-Fine Brickwork Halver Amplifier

  Given any `B`-divisible `ε₀`-halver family `H : (q : ℕ) → ComparatorNetwork (2 * (B * q))`
  with `ε₀ < 1 / 2`, builds an amplified `(2^(L+1) * B)`-divisible halver family
  `brickNet B H sched q` on `2 * (B * (2^L * q))` wires (where `L = sched.length - 1`):

  - At each level `j = L, L-1, ..., 0`, partitions the wires into `2^(L - j + 1)`
    blocks of width `B * 2^j * q` and runs `sched[L - j]` alternating even/odd
    parallel layers of `H (2^j * q)` (`pairLayer` / `brickRounds` / `brickLevels`).
  - Depth is at most `sched.sum * d` (`brickNet_depth_le`).
  - Both `InitialHalved` and `FinalHalved` follow simultaneously from a single
    palindromic suffix/prefix invariant tracked by a 1-trace fixed-point `Nat`
    ratio simulator `evalU` (`brickNet_isEpsilonHalver`). Because `evalU` tracks
    normalized ratios `u_j ≥ S_j / k` starting from `[scale, scale, 0]`, it is
    independent of `k`, `B`, and `q` and verifies in milliseconds via `decide +kernel`.
-/

public import AKS.Halver.BoolCount

@[expose] public section


/-! **Parallel Pair Layers and Coarse-to-Fine Brickwork** -/

/-- Bounds proof that the `i`-th copy of width `2 * b` at `offset + 2 * i * b` fits in `n`. -/
lemma pairOffsetFit {n b offset count : ℕ} (hfit : offset + 2 * count * b ≤ n)
    (i : Fin count) : offset + 2 * i.val * b + 2 * b ≤ n := by
  have h1 : (2 * i.val + 2) * b ≤ 2 * count * b := Nat.mul_le_mul_right b (by have := i.isLt; omega)
  have h2 : offset + 2 * i.val * b + 2 * b = offset + (2 * i.val + 2) * b := by ring
  omega

/-- Starting offsets of `count` adjacent non-overlapping blocks of width `2 * b`. -/
def pairSpecs (n b offset count : ℕ) (hfit : offset + 2 * count * b ≤ n) :
    List { a : ℕ // a + 2 * b ≤ n } :=
  (List.finRange count).map fun i ↦ ⟨offset + 2 * i.val * b, pairOffsetFit hfit i⟩

/-- Distinct blocks in `pairSpecs` have disjoint wire intervals. -/
lemma pairSpecs_pairwise (n b offset count : ℕ) (hfit : offset + 2 * count * b ≤ n) :
    (pairSpecs n b offset count hfit).Pairwise fun x y ↦ x.1 + 2 * b ≤ y.1 ∨ y.1 + 2 * b ≤ x.1 := by
  unfold pairSpecs; rw [List.pairwise_map]
  apply (List.nodup_finRange count).pairwise_of_forall_ne
  intro i _ j _ hij
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
  · left; dsimp only
    have : (2 * i.val + 2) * b ≤ 2 * j.val * b := Nat.mul_le_mul_right b (by omega)
    have : offset + 2 * i.val * b + 2 * b = offset + (2 * i.val + 2) * b := by ring
    omega
  · right; dsimp only
    have : (2 * j.val + 2) * b ≤ 2 * i.val * b := Nat.mul_le_mul_right b (by omega)
    have : offset + 2 * j.val * b + 2 * b = offset + (2 * j.val + 2) * b := by ring
    omega

/-- One parallel layer of `count` wire-disjoint copies of `H` (width `2 * b`) at `offset + 2*i*b`. -/
def pairLayer {b : ℕ} (H : ComparatorNetwork (2 * b)) (n offset count : ℕ)
    (hfit : offset + 2 * count * b ≤ n) : ComparatorNetwork n :=
  ⟨(pairSpecs n b offset count hfit).flatMap fun x ↦ (H.shiftEmbed n x.1 x.2).comparators⟩

/-- Parallel copies in `pairLayer` execute simultaneously, so depth ≤ `H.depth`. -/
lemma pairLayer_depth_le {b : ℕ} (H : ComparatorNetwork (2 * b)) (n offset count : ℕ)
    (hfit : offset + 2 * count * b ≤ n) :
    (pairLayer H n offset count hfit).depth ≤ H.depth := by
  unfold pairLayer
  apply depth_flatMap_disjoint (pairSpecs n b offset count hfit)
    (fun x ↦ (H.shiftEmbed n x.1 x.2).comparators) H.depth
  · intro x _; exact depth_shiftEmbed_le H n x.1 x.2
  · refine (pairSpecs_pairwise n b offset count hfit).imp fun {x y} hxy c₁ hc₁ c₂ hc₂ ↦ ?_
    simp only [ComparatorNetwork.shiftEmbed, List.mem_map] at hc₁ hc₂
    obtain ⟨c₁', _, rfl⟩ := hc₁; obtain ⟨c₂', _, rfl⟩ := hc₂
    have hne : ∀ (u v : Fin (2 * b)), x.1 + u.val ≠ y.1 + v.val := fun u v ↦ by
      rcases hxy with h1 | h2 <;> omega
    exact ⟨⟨fun h ↦ hne _ _ (congr_arg Fin.val h), fun h ↦ hne _ _ (congr_arg Fin.val h)⟩,
           ⟨fun h ↦ hne _ _ (congr_arg Fin.val h), fun h ↦ hne _ _ (congr_arg Fin.val h)⟩⟩

/-- Bounds proof that the odd brickwork layer (`half - 1` copies shifted by `b`) fits in `n`. -/
lemma oddFit {n b half : ℕ} (h : 2 * half * b ≤ n) (hh : 1 ≤ half) :
    b + 2 * (half - 1) * b ≤ n := by
  have : 2 * (half - 1) * b + 2 * b = 2 * half * b := by
    calc 2 * (half - 1) * b + 2 * b = 2 * ((half - 1) + 1) * b := by ring
      _ = 2 * half * b := by rw [Nat.sub_add_cancel hh]
  omega

/-- Alternating even/odd brickwork rounds at block size `b` (`2 * half` blocks). -/
def brickRounds {b : ℕ} (H : ComparatorNetwork (2 * b)) (n half : ℕ)
    (hfit : 2 * half * b ≤ n) (hh : 1 ≤ half) : ℕ → ComparatorNetwork n
  | 0 => ⟨[]⟩
  | r + 1 =>
    let evenNet := pairLayer H n 0 half (by omega)
    match r with
    | 0 => evenNet
    | r' + 1 =>
      let oddNet := pairLayer H n b (half - 1) (oddFit hfit hh)
      ⟨evenNet.comparators ++ oddNet.comparators ++ (brickRounds H n half hfit hh r').comparators⟩

/-- `r` brickwork rounds have depth at most `r * H.depth`. -/
lemma brickRounds_depth_le {b : ℕ} (H : ComparatorNetwork (2 * b)) (n half : ℕ)
    (hfit : 2 * half * b ≤ n) (hh : 1 ≤ half) (r : ℕ) :
    (brickRounds H n half hfit hh r).depth ≤ r * H.depth := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp only [brickRounds, depth_nil, Nat.zero_mul, le_refl]
    | 1 => simpa only [brickRounds, Nat.one_mul] using pairLayer_depth_le H n 0 half (by omega)
    | r' + 2 =>
      unfold brickRounds; dsimp only
      set eNet := pairLayer H n 0 half (by omega)
      set oNet := pairLayer H n b (half - 1) (oddFit hfit hh)
      set rNet := brickRounds H n half hfit hh r'
      have h1 : (⟨eNet.comparators ++ oNet.comparators ++ rNet.comparators⟩ : ComparatorNetwork n).depth ≤
          (⟨eNet.comparators ++ oNet.comparators⟩ : ComparatorNetwork n).depth + rNet.depth :=
        depth_append ⟨eNet.comparators ++ oNet.comparators⟩ rNet
      have h2 : (⟨eNet.comparators ++ oNet.comparators⟩ : ComparatorNetwork n).depth ≤
          eNet.depth + oNet.depth := depth_append eNet oNet
      have he : eNet.depth ≤ H.depth := pairLayer_depth_le H n 0 half (by omega)
      have ho : oNet.depth ≤ H.depth := pairLayer_depth_le H n b (half - 1) (oddFit hfit hh)
      have hr : rNet.depth ≤ r' * H.depth := ih r' (by omega)
      have hmul : (r' + 2) * H.depth = H.depth + H.depth + r' * H.depth := by ring
      omega

/-- Multi-level coarse-to-fine brickwork on a `B`-divisible halver family `H`,
    indexed explicitly by remaining level count `L`. -/
def brickLevels (B : ℕ) (H : (q : ℕ) → ComparatorNetwork (2 * (B * q))) (n q : ℕ) :
    (L half : ℕ) → (sched : List ℕ) → (2 * (half * (B * (2 ^ L * q))) ≤ n) → (1 ≤ half) →
      ComparatorNetwork n
  | _, _, [], _, _ => ⟨[]⟩
  | 0, half, r :: _, hfit, hh =>
    brickRounds (H q) n half (by
      have : 2 * half * (B * q) = 2 * (half * (B * (2 ^ 0 * q))) := by rw [pow_zero, one_mul]; ring
      omega) hh r
  | L + 1, half, r :: rest, hfit, hh =>
    let cur := brickRounds (H (2 ^ (L + 1) * q)) n half (by
      have : 2 * half * (B * (2 ^ (L + 1) * q)) = 2 * (half * (B * (2 ^ (L + 1) * q))) := by ring
      omega) hh r
    let nxt := brickLevels B H n q L (2 * half) rest (by
      have : 2 * (2 * half * (B * (2 ^ L * q))) = 2 * (half * (B * (2 ^ (L + 1) * q))) := by
        rw [pow_succ]; ring
      omega) (by omega)
    ⟨cur.comparators ++ nxt.comparators⟩

/-- Multi-level brickwork depth is bounded by `sched.sum * d`. -/
lemma brickLevels_depth_le {B d : ℕ} {H : (q : ℕ) → ComparatorNetwork (2 * (B * q))}
    (hd : ∀ q, (H q).depth ≤ d) (n q L half : ℕ) (sched : List ℕ)
    (hlen : sched.length = L + 1) (hfit : 2 * (half * (B * (2 ^ L * q))) ≤ n) (hh : 1 ≤ half) :
    (brickLevels B H n q L half sched hfit hh).depth ≤ sched.sum * d := by
  induction L generalizing half sched with
  | zero =>
    match sched with
    | [r] =>
      simp only [brickLevels, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact (brickRounds_depth_le (H q) n half _ hh r).trans (Nat.mul_le_mul_left r (hd q))
  | succ L ih =>
    match sched with
    | r :: rest =>
      simp only [brickLevels, List.sum_cons]
      have hfit1 : 2 * half * (B * (2 ^ (L + 1) * q)) ≤ n := by
        have : 2 * half * (B * (2 ^ (L + 1) * q)) = 2 * (half * (B * (2 ^ (L + 1) * q))) := by ring
        omega
      have hfit2 : 2 * (2 * half * (B * (2 ^ L * q))) ≤ n := by
        have : 2 * (2 * half * (B * (2 ^ L * q))) = 2 * (half * (B * (2 ^ (L + 1) * q))) := by
          rw [pow_succ]; ring
        omega
      have h1 := depth_append (brickRounds (H (2 ^ (L + 1) * q)) n half hfit1 hh r)
        (brickLevels B H n q L (2 * half) rest hfit2 (by omega))
      have h2 := (brickRounds_depth_le (H (2 ^ (L + 1) * q)) n half hfit1 hh r).trans
        (Nat.mul_le_mul_left r (hd _))
      have h3 := ih (2 * half) rest (by simp only [List.length_cons] at hlen; omega) hfit2 (by omega)
      calc _ ≤ r * d + rest.sum * d := le_trans h1 (Nat.add_le_add h2 h3)
        _ = (r + rest.sum) * d := by ring

/-- Coarse-to-fine brickwork network on `2 * (B * (2 ^ (sched.length - 1) * q))` wires
    built from a `B`-divisible halver family `H`. -/
def brickNet (B : ℕ) (H : (q : ℕ) → ComparatorNetwork (2 * (B * q))) (sched : List ℕ) (q : ℕ) :
    ComparatorNetwork (2 * (B * (2 ^ (sched.length - 1) * q))) :=
  brickLevels B H (2 * (B * (2 ^ (sched.length - 1) * q))) q (sched.length - 1) 1 sched
    (by rw [Nat.one_mul]) le_rfl

/-- Depth of `brickNet B H sched q` is at most `sched.sum * d`. -/
theorem brickNet_depth_le {B d : ℕ} {H : (q : ℕ) → ComparatorNetwork (2 * (B * q))}
    (hd : ∀ q, (H q).depth ≤ d) (sched : List ℕ) (hsched : 1 ≤ sched.length) (q : ℕ) :
    (brickNet B H sched q).depth ≤ sched.sum * d :=
  brickLevels_depth_le hd _ q (sched.length - 1) 1 sched (by omega) _ le_rfl


/-! **1-Trace Fixed-Point Simulator (`evalU`)** -/

/-- Exact integer ceiling update for one `(en / ed)`-halver acting between boundary
    ratios `u` and `v` across blocks of scaled capacity `cap`. -/
def stepPair (en ed cap u v : ℕ) : ℕ :=
  let b1 := (en * u + (ed - en) * v + ed - 1) / ed
  let num2 := (ed - en) * u + en * v
  let sub2 := (ed - 2 * en) * cap
  let b2 := if num2 > sub2 then (num2 - sub2 + ed - 1) / ed else 0
  max b1 b2

/-- Simulator update for an even brickwork pass (updates odd-indexed midpoints). -/
def evenPass (en ed cap : ℕ) : List ℕ → List ℕ
  | u :: _ :: v :: rest => u :: stepPair en ed cap u v :: evenPass en ed cap (v :: rest)
  | xs => xs

/-- Simulator update for an odd brickwork pass (updates interior even-indexed midpoints). -/
def oddPass (en ed cap : ℕ) : List ℕ → List ℕ
  | x :: rest => x :: evenPass en ed cap rest
  | [] => []

/-- Simulator update for `r` alternating even/odd brickwork rounds. -/
def runRounds (en ed cap : ℕ) : ℕ → List ℕ → List ℕ
  | 0, s => s
  | r + 1, s =>
    let s1 := evenPass en ed cap s
    match r with
    | 0 => s1
    | r' + 1 => runRounds en ed cap r' (oddPass en ed cap s1)

/-- Refine a ratio profile to twice as many blocks using tail-count antitonicity. -/
def splitU : List ℕ → List ℕ
  | a :: b :: rest => a :: a :: splitU (b :: rest)
  | xs => xs

/-- Multi-level ratio trace matching `brickLevels`. -/
def runLevels (en ed K : ℕ) : (L : ℕ) → List ℕ → List ℕ → List ℕ
  | _, [], s => s
  | 0, r :: _, s => runRounds en ed K r s
  | L + 1, r :: rest, s => runLevels en ed K L rest (splitU (runRounds en ed (2 ^ (L + 1) * K) r s))

/-- Evaluates the midpoint ratio upper bound (scaled by `2 ^ (sched.length - 1) * K`). -/
def evalU (en ed K : ℕ) (sched : List ℕ) : ℕ :=
  let half := 2 ^ (sched.length - 1)
  let scale := half * K
  (runLevels en ed K (sched.length - 1) sched [scale, scale, 0]).getD half 0

lemma evenPass_length (en ed cap : ℕ) (xs : List ℕ) :
    (evenPass en ed cap xs).length = xs.length := by
  match xs with
  | [] | [_] | [_, _] => rfl
  | _ :: _ :: v :: rest =>
    simp only [evenPass, List.length_cons]
    have := evenPass_length en ed cap (v :: rest); simp only [List.length_cons] at this; omega

lemma oddPass_length (en ed cap : ℕ) (xs : List ℕ) :
    (oddPass en ed cap xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons _ rest => simp only [oddPass, List.length_cons, evenPass_length]

lemma runRounds_length (en ed cap r : ℕ) (u : List ℕ) :
    (runRounds en ed cap r u).length = u.length := by
  induction r using Nat.strong_induction_on generalizing u with
  | h r ih =>
    match r with
    | 0 => rfl
    | 1 => exact evenPass_length en ed cap u
    | r' + 2 =>
      unfold runRounds; dsimp only
      rw [ih r' (by omega), oddPass_length, evenPass_length]

lemma evenPass_getD_even (en ed cap : ℕ) (xs : List ℕ) (i : ℕ) :
    (evenPass en ed cap xs).getD (2 * i) 0 = xs.getD (2 * i) 0 := by
  induction i generalizing xs with
  | zero => match xs with | [] | [_] | [_, _] | _ :: _ :: _ :: _ => rfl
  | succ i ih =>
    match xs with
    | [] | [_] | [_, _] => rfl
    | _ :: _ :: v :: rest =>
      simp only [evenPass, show 2 * (i + 1) = 2 * i + 2 from by omega, List.getD_cons_succ]
      exact ih (v :: rest)

lemma evenPass_getD_odd (en ed cap : ℕ) (xs : List ℕ) (i : ℕ) (hi : 2 * i + 2 < xs.length) :
    (evenPass en ed cap xs).getD (2 * i + 1) 0 =
      stepPair en ed cap (xs.getD (2 * i) 0) (xs.getD (2 * i + 2) 0) := by
  induction i generalizing xs with
  | zero =>
    match xs with
    | [] | [_] | [_, _] => simp only [List.length_nil, List.length_cons] at hi; omega
    | _ :: _ :: _ :: _ => rfl
  | succ i ih =>
    match xs with
    | [] | [_] | [_, _] => simp only [List.length_nil, List.length_cons] at hi; omega
    | _ :: _ :: v :: rest =>
      simp only [evenPass, show 2 * (i + 1) = 2 * i + 2 from by omega, List.getD_cons_succ]
      exact ih (v :: rest) (by simp only [List.length_cons] at hi ⊢; omega)

lemma splitU_length (xs : List ℕ) (h : 1 ≤ xs.length) : (splitU xs).length = 2 * xs.length - 1 := by
  match xs with
  | [] => simp only [List.length_nil] at h; omega
  | [_] => rfl
  | _ :: b :: rest =>
    simp only [splitU, List.length_cons]
    have := splitU_length (b :: rest) (by simp only [List.length_cons]; omega)
    simp only [List.length_cons] at this; omega

lemma splitU_getD (xs : List ℕ) (t : ℕ) (ht : t < 2 * xs.length - 1) :
    (splitU xs).getD t 0 = xs.getD (t / 2) 0 := by
  induction xs generalizing t with
  | nil => simp only [List.length_nil] at ht; omega
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_singleton] at ht
      have ht0 : t = 0 := by omega
      subst ht0; rfl
    | cons b rest' =>
      simp only [splitU]
      match t with
      | 0 => rfl
      | 1 => rfl
      | t' + 2 =>
        simp only [List.getD_cons_succ, show (t' + 2) / 2 = t' / 2 + 1 from by omega]
        exact ih t' (by simp only [List.length_cons] at ht ⊢; omega)


/-! **Soundness of the 1-Trace Simulator** -/

/-- `stepPair` upper-bounds the real halver recurrence in scaled ratio coordinates. -/
lemma stepPair_sound {en ed cap u v : ℕ} {S_u S_v b k scale : ℝ}
    (hed : 0 < ed) (hen : 2 * en ≤ ed) (hk : 0 ≤ k) (hscale : 0 ≤ scale)
    (hSu : S_u * scale ≤ (u : ℝ) * k) (hSv : S_v * scale ≤ (v : ℝ) * k)
    (hcap : (cap : ℝ) * k ≤ b * scale) :
    max (((en : ℝ) / ed) * S_u + (1 - (en : ℝ) / ed) * S_v)
        ((1 - (en : ℝ) / ed) * S_u + ((en : ℝ) / ed) * S_v - (1 - 2 * ((en : ℝ) / ed)) * b) * scale ≤
      (stepPair en ed cap u v : ℝ) * k := by
  have hed_r : (0 : ℝ) < ed := Nat.cast_pos.mpr hed
  have h1m : (1 : ℝ) - (en : ℝ) / ed = ((ed - en : ℕ) : ℝ) / ed := by
    rw [Nat.cast_sub (by omega), sub_div, div_self hed_r.ne']
  have h1m2 : (1 : ℝ) - 2 * ((en : ℝ) / ed) = ((ed - 2 * en : ℕ) : ℝ) / ed := by
    rw [Nat.cast_sub hen, Nat.cast_mul, Nat.cast_ofNat, sub_div, div_self hed_r.ne', mul_div_assoc]
  have hceil : ∀ a : ℕ, (a : ℝ) / ed ≤ (((a + ed - 1) / ed : ℕ) : ℝ) := fun a ↦ by
    rw [div_le_iff₀ hed_r]
    have hdiv := Nat.div_add_mod (a + ed - 1) ed
    have hmod := Nat.mod_lt (a + ed - 1) hed
    have hcomm : ed * ((a + ed - 1) / ed) = (a + ed - 1) / ed * ed := Nat.mul_comm _ _
    exact_mod_cast (show a ≤ (a + ed - 1) / ed * ed by omega)
  unfold stepPair
  rw [Nat.cast_max, max_mul_of_nonneg _ _ hk, max_mul_of_nonneg _ _ hscale]
  apply max_le_max
  · rw [h1m]
    have h1 := mul_le_mul_of_nonneg_left hSu (show (0 : ℝ) ≤ (en : ℝ) / ed by positivity)
    have h2 := mul_le_mul_of_nonneg_left hSv (show (0 : ℝ) ≤ ((ed - en : ℕ) : ℝ) / ed by positivity)
    have hcast : ((en * u + (ed - en) * v : ℕ) : ℝ) = (en : ℝ) * (u : ℝ) + ((ed - en : ℕ) : ℝ) * (v : ℝ) := by
      push_cast; ring
    have hstep : ((en : ℝ) / ed * S_u + ((ed - en : ℕ) : ℝ) / ed * S_v) * scale ≤
        ((en * u + (ed - en) * v : ℕ) : ℝ) / ed * k := by
      rw [hcast]
      calc ((en : ℝ) / ed * S_u + ((ed - en : ℕ) : ℝ) / ed * S_v) * scale
          = (en : ℝ) / ed * (S_u * scale) + ((ed - en : ℕ) : ℝ) / ed * (S_v * scale) := by ring
        _ ≤ (en : ℝ) / ed * ((u : ℝ) * k) + ((ed - en : ℕ) : ℝ) / ed * ((v : ℝ) * k) := add_le_add h1 h2
        _ = ((en : ℝ) * (u : ℝ) + ((ed - en : ℕ) : ℝ) * (v : ℝ)) / ed * k := by ring
    exact hstep.trans (mul_le_mul_of_nonneg_right (hceil _) hk)
  · rw [h1m, h1m2]
    have h1 := mul_le_mul_of_nonneg_left hSu (show (0 : ℝ) ≤ ((ed - en : ℕ) : ℝ) / ed by positivity)
    have h2 := mul_le_mul_of_nonneg_left hSv (show (0 : ℝ) ≤ (en : ℝ) / ed by positivity)
    have h3 := mul_le_mul_of_nonneg_left hcap (show (0 : ℝ) ≤ ((ed - 2 * en : ℕ) : ℝ) / ed by positivity)
    have hcast1 : (((ed - en) * u + en * v : ℕ) : ℝ) = ((ed - en : ℕ) : ℝ) * (u : ℝ) + (en : ℝ) * (v : ℝ) := by
      push_cast; ring
    have hcast2 : (((ed - 2 * en) * cap : ℕ) : ℝ) = ((ed - 2 * en : ℕ) : ℝ) * (cap : ℝ) := by
      push_cast; ring
    have hstep : (((ed - en : ℕ) : ℝ) / ed * S_u + (en : ℝ) / ed * S_v -
        ((ed - 2 * en : ℕ) : ℝ) / ed * b) * scale ≤
        ((((ed - en) * u + en * v : ℕ) : ℝ) - (((ed - 2 * en) * cap : ℕ) : ℝ)) / ed * k := by
      rw [hcast1, hcast2]
      calc (((ed - en : ℕ) : ℝ) / ed * S_u + (en : ℝ) / ed * S_v -
              ((ed - 2 * en : ℕ) : ℝ) / ed * b) * scale
          = ((ed - en : ℕ) : ℝ) / ed * (S_u * scale) + (en : ℝ) / ed * (S_v * scale) -
              ((ed - 2 * en : ℕ) : ℝ) / ed * (b * scale) := by ring
        _ ≤ ((ed - en : ℕ) : ℝ) / ed * ((u : ℝ) * k) + (en : ℝ) / ed * ((v : ℝ) * k) -
              ((ed - 2 * en : ℕ) : ℝ) / ed * ((cap : ℝ) * k) := by linarith
        _ = (((ed - en : ℕ) : ℝ) * (u : ℝ) + (en : ℝ) * (v : ℝ) -
              ((ed - 2 * en : ℕ) : ℝ) * (cap : ℝ)) / ed * k := by ring
    refine hstep.trans (mul_le_mul_of_nonneg_right ?_ hk)
    split
    · next hgt => rw [← Nat.cast_sub (le_of_lt hgt)]; exact hceil _
    · next hle =>
      push_neg at hle
      have : (((ed - en) * u + en * v : ℕ) : ℝ) ≤ (((ed - 2 * en) * cap : ℕ) : ℝ) := by exact_mod_cast hle
      simp only [Nat.cast_zero]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hed_r.le

/-- A flatMap of shifted copies preserves `tailCount` at every boundary outside all windows. -/
lemma foldl_shiftEmbed_preserves {n len : ℕ}
    (nets : List { a : ℕ // a + len ≤ n }) (H : ComparatorNetwork len)
    (rev : Bool) (v : Fin n → Bool) (pos : ℕ)
    (hpos : ∀ x ∈ nets, if rev then pos ≤ n - (x.1 + len) ∨ n - x.1 ≤ pos
                        else pos ≤ x.1 ∨ x.1 + len ≤ pos) :
    tailCount rev
      ((⟨nets.flatMap fun x ↦ (H.shiftEmbed n x.1 x.2).comparators⟩ : ComparatorNetwork n).exec v) pos =
      tailCount rev v pos := by
  induction nets generalizing v with
  | nil => simp only [List.flatMap_nil, ComparatorNetwork.exec, List.foldl_nil]
  | cons x rest ih =>
    have happ : (⟨(x :: rest).flatMap fun y ↦ (H.shiftEmbed n y.1 y.2).comparators⟩ : ComparatorNetwork n).exec v =
        (⟨rest.flatMap fun y ↦ (H.shiftEmbed n y.1 y.2).comparators⟩ : ComparatorNetwork n).exec
          ((H.shiftEmbed n x.1 x.2).exec v) := by
      simp only [ComparatorNetwork.exec, List.flatMap_cons, List.foldl_append]
    rw [happ, ih _ (fun y hy ↦ hpos y (List.mem_cons_of_mem x hy))]
    exact shiftEmbed_preserves_tailCount H x.2 rev v pos (hpos x (List.mem_cons_self ..))

/-- Midpoint bound for any single window `x₀` inside a pairwise-disjoint layer of `ε`-halvers. -/
lemma foldl_shiftEmbed_mid {n b : ℕ} {H : ComparatorNetwork (2 * b)} {ε : ℝ}
    (hH : IsEpsilonHalver H ε) (nets : List { a : ℕ // a + 2 * b ≤ n })
    (hdisj : nets.Pairwise fun x y ↦ x.1 + 2 * b ≤ y.1 ∨ y.1 + 2 * b ≤ x.1)
    (rev : Bool) (v : Fin n → Bool) (x₀ : { a : ℕ // a + 2 * b ≤ n }) (hx₀ : x₀ ∈ nets) :
    let p := if rev then n - (x₀.1 + 2 * b) else x₀.1
    (tailCount rev
      ((⟨nets.flatMap fun x ↦ (H.shiftEmbed n x.1 x.2).comparators⟩ : ComparatorNetwork n).exec v) (p + b) : ℝ) ≤
      max (ε * (tailCount rev v p : ℝ) + (1 - ε) * (tailCount rev v (p + 2 * b) : ℝ))
          ((1 - ε) * (tailCount rev v p : ℝ) + ε * (tailCount rev v (p + 2 * b) : ℝ) -
            (1 - 2 * ε) * (b : ℝ)) := by
  induction nets generalizing v with
  | nil => exact absurd hx₀ List.not_mem_nil
  | cons x rest ih =>
    have happ : (⟨(x :: rest).flatMap fun y ↦ (H.shiftEmbed n y.1 y.2).comparators⟩ : ComparatorNetwork n).exec v =
        (⟨rest.flatMap fun y ↦ (H.shiftEmbed n y.1 y.2).comparators⟩ : ComparatorNetwork n).exec
          ((H.shiftEmbed n x.1 x.2).exec v) := by
      simp only [ComparatorNetwork.exec, List.flatMap_cons, List.foldl_append]
    rw [List.pairwise_cons] at hdisj
    rcases List.mem_cons.mp hx₀ with rfl | hmem
    · intro p; rw [happ]
      have hpres := foldl_shiftEmbed_preserves rest H rev ((H.shiftEmbed n x₀.1 x₀.2).exec v) (p + b)
        (fun y hy ↦ by
          have hxy := hdisj.1 y hy; have hx2 := x₀.2; have hy2 := y.2
          cases rev <;> simp only [p, Bool.false_eq_true, ↓reduceIte] at * <;>
            rcases hxy with h1 | h2 <;> omega)
      rw [hpres]; exact shiftEmbed_halver_mid hH x₀.2 rev v
    · intro p; rw [happ]
      have hxx0 := hdisj.1 x₀ hmem; have hx2 := x.2; have hx02 := x₀.2
      have hpres_p := shiftEmbed_preserves_tailCount H x.2 rev v p (by
        cases rev <;> simp only [p, Bool.false_eq_true, ↓reduceIte] at * <;>
          rcases hxx0 with h1 | h2 <;> omega)
      have hpres_p2 := shiftEmbed_preserves_tailCount H x.2 rev v (p + 2 * b) (by
        cases rev <;> simp only [p, Bool.false_eq_true, ↓reduceIte] at * <;>
          rcases hxx0 with h1 | h2 <;> omega)
      have hrec := ih hdisj.2 ((H.shiftEmbed n x.1 x.2).exec v) hmem
      dsimp only at hrec
      rw [hpres_p, hpres_p2] at hrec; exact hrec

/-- Even/odd brickwork passes preserve `tailCount` at every boundary not bisected by a copy of `H`. -/
lemma brickPass_preserves {n b half : ℕ} (H : ComparatorNetwork (2 * b))
    (hn : 2 * half * b = n) (hh : 1 ≤ half) (rev isOdd : Bool) (v : Fin n → Bool)
    (hfit : (if isOdd then b else 0) + 2 * (if isOdd then half - 1 else half) * b ≤ n)
    {t : ℕ} (ht : t ≤ 2 * half)
    (hcond : t = 0 ∨ t = 2 * half ∨ (if isOdd then t % 2 = 1 else t % 2 = 0)) :
    tailCount rev ((pairLayer H n (if isOdd then b else 0) (if isOdd then half - 1 else half) hfit).exec v) (t * b) =
      tailCount rev v (t * b) := by
  unfold pairLayer
  apply foldl_shiftEmbed_preserves
  intro x hx
  simp only [pairSpecs, List.mem_map, List.mem_finRange, true_and] at hx
  obtain ⟨i, rfl⟩ := hx; have hi := i.isLt
  set p := if isOdd then 1 else 0
  have hstart : (if isOdd then b else 0) + 2 * i.val * b = (2 * i.val + p) * b := by
    cases isOdd <;> (simp only [p, Bool.false_eq_true, ↓reduceIte]; ring)
  have hend : (if isOdd then b else 0) + 2 * i.val * b + 2 * b = (2 * i.val + p + 2) * b := by
    rw [hstart]; ring
  have hbound : 2 * i.val + p + 2 ≤ 2 * half := by
    cases isOdd <;> (simp only [p, Bool.false_eq_true, ↓reduceIte] at hi ⊢; omega)
  cases rev with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hend, hstart]
    rcases le_or_gt t (2 * i.val + p) with hle | hgt
    · left; exact Nat.mul_le_mul_right b hle
    · right; apply Nat.mul_le_mul_right b
      rcases hcond with rfl | rfl | hpar
      · omega
      · omega
      · cases isOdd <;> (simp only [p, Bool.false_eq_true, ↓reduceIte] at hpar hgt ⊢; omega)
  | true =>
    simp only [↓reduceIte]
    rw [hend, hstart]
    rcases le_or_gt (t + (2 * i.val + p + 2)) (2 * half) with hle | hgt
    · left
      have h1 : (t + (2 * i.val + p + 2)) * b ≤ 2 * half * b := Nat.mul_le_mul_right b hle
      have h2 : t * b + (2 * i.val + p + 2) * b = (t + (2 * i.val + p + 2)) * b := by ring
      omega
    · right
      have h1 : 2 * half * b ≤ (t + (2 * i.val + p)) * b := by
        apply Nat.mul_le_mul_right b
        rcases hcond with rfl | rfl | hpar
        · omega
        · omega
        · cases isOdd <;> (simp only [p, Bool.false_eq_true, ↓reduceIte] at hpar hgt ⊢; omega)
      have h2 : t * b + (2 * i.val + p) * b = (t + (2 * i.val + p)) * b := by ring
      omega

/-- Midpoint update for the `j`-th active halver in an even or odd brickwork pass. -/
lemma brickPass_mid_step {n b half en ed cap : ℕ} {H : ComparatorNetwork (2 * b)}
    (hed : 0 < ed) (hen : 2 * en ≤ ed) (hH : IsEpsilonHalver H ((en : ℝ) / ed))
    (hn : 2 * half * b = n) (hh : 1 ≤ half) (rev isOdd : Bool) (v : Fin n → Bool)
    {k scale : ℝ} (hk : 0 ≤ k) (hscale : 0 ≤ scale) (hcap : (cap : ℝ) * k ≤ (b : ℝ) * scale)
    {u : List ℕ}
    (hu : ∀ t ≤ 2 * half, (tailCount rev v (t * b) : ℝ) * scale ≤ (u.getD t 0 : ℝ) * k)
    (hfit : (if isOdd then b else 0) + 2 * (if isOdd then half - 1 else half) * b ≤ n)
    {j : ℕ} (hj : j < if isOdd then half - 1 else half) :
    let p := if isOdd then 1 else 0
    (tailCount rev ((pairLayer H n (if isOdd then b else 0) (if isOdd then half - 1 else half) hfit).exec v)
        ((2 * j + p + 1) * b) : ℝ) * scale ≤
      (stepPair en ed cap (u.getD (2 * j + p) 0) (u.getD (2 * j + p + 2) 0) : ℝ) * k := by
  intro p
  set offset := if isOdd then b else 0
  set count := if isOdd then half - 1 else half
  let idx : Fin count := if rev then ⟨count - 1 - j, by omega⟩ else ⟨j, hj⟩
  let x₀ : { a : ℕ // a + 2 * b ≤ n } := ⟨offset + 2 * idx.val * b, pairOffsetFit hfit idx⟩
  have hx₀ : x₀ ∈ pairSpecs n b offset count hfit := by
    simp only [pairSpecs, List.mem_map, List.mem_finRange, true_and]; exact ⟨idx, rfl⟩
  unfold pairLayer
  have hmid := foldl_shiftEmbed_mid hH (pairSpecs n b offset count hfit)
    (pairSpecs_pairwise n b offset count hfit) rev v x₀ hx₀
  have hp : (if rev then n - (x₀.1 + 2 * b) else x₀.1) = (2 * j + p) * b := by
    cases rev with
    | false => cases isOdd <;> (simp only [x₀, idx, offset, p, Bool.false_eq_true, ↓reduceIte]; ring)
    | true =>
      simp only [↓reduceIte, x₀, idx]
      have hsum : offset + 2 * (count - 1 - j) * b + 2 * b + (2 * j + p) * b = 2 * half * b := by
        cases isOdd with
        | false =>
          simp only [offset, count, p, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hj ⊢
          calc 2 * (half - 1 - j) * b + 2 * b + 2 * j * b
              = 2 * (half - 1 - j + 1 + j) * b := by ring
            _ = 2 * half * b := by rw [show half - 1 - j + 1 + j = half from by omega]
        | true =>
          simp only [offset, count, p, ↓reduceIte] at hj ⊢
          calc b + 2 * (half - 1 - 1 - j) * b + 2 * b + (2 * j + 1) * b
              = (2 * (half - 1 - 1 - j) + 2 * j + 4) * b := by ring
            _ = 2 * half * b := by rw [show 2 * (half - 1 - 1 - j) + 2 * j + 4 = 2 * half from by omega]
      omega
  dsimp only at hmid
  rw [hp, show (2 * j + p) * b + b = (2 * j + p + 1) * b from by ring,
      show (2 * j + p) * b + 2 * b = (2 * j + p + 2) * b from by ring] at hmid
  have h2 : 2 * j + p + 2 ≤ 2 * half := by
    cases isOdd <;> (simp only [count, p, Bool.false_eq_true, ↓reduceIte] at hj ⊢; omega)
  exact (mul_le_mul_of_nonneg_right hmid hscale).trans
    (stepPair_sound hed hen hk hscale (hu (2 * j + p) (by omega)) (hu (2 * j + p + 2) h2) hcap)

/-- Unified soundness for one brickwork pass: `isOdd = false` (`evenPass`) and `isOdd = true` (`oddPass`). -/
lemma brickPass_sound {n b half en ed cap : ℕ} {H : ComparatorNetwork (2 * b)}
    (hed : 0 < ed) (hen : 2 * en ≤ ed) (hH : IsEpsilonHalver H ((en : ℝ) / ed))
    (hn : 2 * half * b = n) (hh : 1 ≤ half) (rev isOdd : Bool) (v : Fin n → Bool)
    {k scale : ℝ} (hk : 0 ≤ k) (hscale : 0 ≤ scale) (hcap : (cap : ℝ) * k ≤ (b : ℝ) * scale)
    {u : List ℕ} (hulen : u.length = 2 * half + 1)
    (hu : ∀ t ≤ 2 * half, (tailCount rev v (t * b) : ℝ) * scale ≤ (u.getD t 0 : ℝ) * k) :
    let offset := if isOdd then b else 0
    let count := if isOdd then half - 1 else half
    have hfit : offset + 2 * count * b ≤ n := by
      cases isOdd <;> simp only [offset, count, Bool.false_eq_true, ↓reduceIte]
      · omega
      · exact oddFit (by omega) hh
    ∀ t ≤ 2 * half,
      (tailCount rev ((pairLayer H n offset count hfit).exec v) (t * b) : ℝ) * scale ≤
        ((if isOdd then oddPass en ed cap u else evenPass en ed cap u).getD t 0 : ℝ) * k := by
  intro offset count hfit t ht
  cases isOdd with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
    · rw [evenPass_getD_even, brickPass_preserves H hn hh rev false v hfit ht
        (Or.inr (Or.inr (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)))]
      exact hu (2 * j) ht
    · rw [evenPass_getD_odd en ed cap u j (by omega)]
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
        brickPass_mid_step hed hen hH hn hh rev false v hk hscale hcap hu hfit (j := j) (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  | true =>
    simp only [↓reduceIte]
    rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
    · cases j with
      | zero =>
        cases u with
        | nil => simp only [List.length_nil] at hulen; omega
        | cons _ _ =>
          simp only [oddPass]
          rw [brickPass_preserves H hn hh rev true v hfit ht (Or.inl rfl)]
          exact hu 0 ht
      | succ j =>
        by_cases hlast : 2 * (j + 1) = 2 * half
        · rw [hlast, tailCount_ge_len rev _ (by omega)]; simp only [Nat.cast_zero, zero_mul]
          exact mul_nonneg (Nat.cast_nonneg _) hk
        · cases u with
          | nil => simp only [List.length_nil] at hulen; omega
          | cons _ rest =>
            simp only [oddPass, show 2 * (j + 1) = (2 * j + 1) + 1 from by omega, List.getD_cons_succ]
            rw [evenPass_getD_odd en ed cap rest j (by simp only [List.length_cons] at hulen; omega)]
            simpa only [↓reduceIte, show 2 * j + 1 + 1 = (2 * j + 1) + 1 from rfl] using
              brickPass_mid_step hed hen hH hn hh rev true v hk hscale hcap hu hfit (j := j)
                (by simp only [↓reduceIte]; omega)
    · cases u with
      | nil => simp only [List.length_nil] at hulen; omega
      | cons _ rest =>
        simp only [oddPass, List.getD_cons_succ, evenPass_getD_even]
        rw [brickPass_preserves H hn hh rev true v hfit ht
          (Or.inr (Or.inr (by simp only [↓reduceIte]; omega)))]
        exact hu (2 * j + 1) ht

/-- Soundness of `r` alternating brickwork rounds against `runRounds`. -/
lemma brickRounds_sound {n b half en ed cap : ℕ} {H : ComparatorNetwork (2 * b)}
    (hed : 0 < ed) (hen : 2 * en ≤ ed) (hH : IsEpsilonHalver H ((en : ℝ) / ed))
    (hn : 2 * half * b = n) (hh : 1 ≤ half) (rev : Bool) (r : ℕ) (v : Fin n → Bool)
    {k scale : ℝ} (hk : 0 ≤ k) (hscale : 0 ≤ scale) (hcap : (cap : ℝ) * k ≤ (b : ℝ) * scale)
    {u : List ℕ} (hulen : u.length = 2 * half + 1)
    (hu : ∀ t ≤ 2 * half, (tailCount rev v (t * b) : ℝ) * scale ≤ (u.getD t 0 : ℝ) * k) :
    ∀ t ≤ 2 * half,
      (tailCount rev ((brickRounds H n half (by omega) hh r).exec v) (t * b) : ℝ) * scale ≤
        ((runRounds en ed cap r u).getD t 0 : ℝ) * k := by
  induction r using Nat.strong_induction_on generalizing v u with
  | h r ih =>
    match r with
    | 0 => simpa only [brickRounds, runRounds, ComparatorNetwork.exec, List.foldl_nil] using hu
    | 1 =>
      simpa only [brickRounds, runRounds, Bool.false_eq_true, ↓reduceIte] using
        brickPass_sound hed hen hH hn hh rev false v hk hscale hcap hulen hu
    | r' + 2 =>
      unfold brickRounds runRounds; dsimp only
      have happ : (⟨(pairLayer H n 0 half (by omega)).comparators ++
          (pairLayer H n b (half - 1) (oddFit (by omega) hh)).comparators ++
          (brickRounds H n half (by omega) hh r').comparators⟩ : ComparatorNetwork n).exec v =
          (brickRounds H n half (by omega) hh r').exec
            ((pairLayer H n b (half - 1) (oddFit (by omega) hh)).exec
              ((pairLayer H n 0 half (by omega)).exec v)) := by
        simp only [ComparatorNetwork.exec, List.foldl_append]
      rw [happ]
      have h1 := brickPass_sound hed hen hH hn hh rev false v hk hscale hcap hulen hu
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have h2 := brickPass_sound hed hen hH hn hh rev true _ hk hscale hcap
        (by rw [evenPass_length, hulen]) h1
      simp only [↓reduceIte] at h2
      exact ih r' (by omega) _ (by rw [oddPass_length, evenPass_length, hulen]) h2

/-- Multi-level soundness of `brickLevels` against `runLevels`. -/
lemma brickLevels_sound {n B en ed : ℕ} {H : (q : ℕ) → ComparatorNetwork (2 * (B * q))}
    (hed : 0 < ed) (hen : 2 * en ≤ ed) (hH : ∀ q, IsEpsilonHalver (H q) ((en : ℝ) / ed))
    (rev : Bool) (q K L half : ℕ) (sched : List ℕ) (hlen : sched.length = L + 1)
    (hn : 2 * (half * (B * (2 ^ L * q))) = n) (hh : 1 ≤ half) (v : Fin n → Bool)
    {k scale : ℝ} (hk : 0 ≤ k) (hscale : 0 ≤ scale)
    (hkm : k * (K : ℝ) ≤ ((B * q : ℕ) : ℝ) * scale)
    {u : List ℕ} (hulen : u.length = 2 * half + 1)
    (hu : ∀ t ≤ 2 * half, (tailCount rev v (t * (B * (2 ^ L * q))) : ℝ) * scale ≤ (u.getD t 0 : ℝ) * k) :
    ∀ t ≤ 2 * (half * 2 ^ L),
      (tailCount rev ((brickLevels B H n q L half sched (by omega) hh).exec v) (t * (B * q)) : ℝ) * scale ≤
        ((runLevels en ed K L sched u).getD t 0 : ℝ) * k := by
  induction L generalizing half sched v u with
  | zero =>
    match sched with
    | [r] =>
      simp only [brickLevels, runLevels, pow_zero, one_mul, Nat.mul_one] at hn hu ⊢
      have hn' : 2 * half * (B * q) = n := by rw [Nat.mul_assoc]; exact hn
      exact brickRounds_sound hed hen (hH q) hn' hh rev r v hk hscale (by linarith) hulen hu
  | succ L ih =>
    match sched with
    | r :: rest =>
      simp only [brickLevels, runLevels]
      have hcap : ((2 ^ (L + 1) * K : ℕ) : ℝ) * k ≤ ((B * (2 ^ (L + 1) * q) : ℕ) : ℝ) * scale := by
        have hmul : ((B * (2 ^ (L + 1) * q) : ℕ) : ℝ) = (2 : ℝ) ^ (L + 1) * ((B * q : ℕ) : ℝ) := by
          push_cast; ring
        have hmulK : ((2 ^ (L + 1) * K : ℕ) : ℝ) = (2 : ℝ) ^ (L + 1) * (K : ℝ) := by push_cast; ring
        rw [hmul, hmulK]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (L + 1)]
      have hn1 : 2 * half * (B * (2 ^ (L + 1) * q)) = n := by
        have : 2 * half * (B * (2 ^ (L + 1) * q)) = 2 * (half * (B * (2 ^ (L + 1) * q))) := by ring
        omega
      have h1 := brickRounds_sound hed hen (hH (2 ^ (L + 1) * q)) hn1 hh
        rev r v hk hscale hcap hulen hu
      set v1 := (brickRounds (H (2 ^ (L + 1) * q)) n half hn1.le hh r).exec v
      set u1 := runRounds en ed (2 ^ (L + 1) * K) r u
      have hu1_len : u1.length = 2 * half + 1 := by rw [runRounds_length, hulen]
      have hn' : 2 * (2 * half * (B * (2 ^ L * q))) = n := by
        have : 2 * (2 * half * (B * (2 ^ L * q))) = 2 * (half * (B * (2 ^ (L + 1) * q))) := by
          rw [pow_succ]; ring
        omega
      have happ : (⟨(brickRounds (H (2 ^ (L + 1) * q)) n half hn1.le hh r).comparators ++
          (brickLevels B H n q L (2 * half) rest hn'.le (by omega)).comparators⟩ : ComparatorNetwork n).exec v =
          (brickLevels B H n q L (2 * half) rest hn'.le (by omega)).exec v1 := by
        simp only [v1, ComparatorNetwork.exec, List.foldl_append]
      rw [happ]
      have hsplit_len : (splitU u1).length = 2 * (2 * half) + 1 := by
        rw [splitU_length u1 (by omega), hu1_len]; omega
      have hsplit : ∀ t ≤ 2 * (2 * half),
          (tailCount rev v1 (t * (B * (2 ^ L * q))) : ℝ) * scale ≤ ((splitU u1).getD t 0 : ℝ) * k := by
        intro t ht
        rw [splitU_getD u1 t (by rw [hu1_len]; omega)]
        have hpos_le : (t / 2) * (B * (2 ^ (L + 1) * q)) ≤ t * (B * (2 ^ L * q)) := by
          rw [pow_succ]
          have : 2 * (t / 2) ≤ t := Nat.mul_div_le t 2
          calc (t / 2) * (B * (2 ^ L * 2 * q)) = (2 * (t / 2)) * (B * (2 ^ L * q)) := by ring
            _ ≤ t * (B * (2 ^ L * q)) := Nat.mul_le_mul_right _ this
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tailCount_antitone rev v1 hpos_le)) hscale).trans
          (h1 (t / 2) (by omega))
      have hrec := ih (2 * half) rest (by simp only [List.length_cons] at hlen; omega) hn' (by omega) v1 hsplit_len hsplit
      intro t ht
      exact hrec t (by rw [pow_succ] at ht; linarith)

/-- Main brickwork soundness theorem: a single 1-trace `decide +kernel` inequality certifies
    `IsEpsilonHalver (brickNet B H sched q) (outNum / outDen)` for all `q : ℕ`. -/
theorem brickNet_isEpsilonHalver {B en ed K outNum outDen : ℕ}
    {H : (q : ℕ) → ComparatorNetwork (2 * (B * q))}
    (hed : 0 < ed) (hen : 2 * en ≤ ed) (hK : 0 < K) (houtDen : 0 < outDen)
    (hH : ∀ q, IsEpsilonHalver (H q) ((en : ℝ) / ed))
    (sched : List ℕ) (hsched : 1 ≤ sched.length)
    (hcert : evalU en ed K sched * outDen ≤ outNum * (2 ^ (sched.length - 1) * K))
    (q : ℕ) :
    IsEpsilonHalver (brickNet B H sched q) ((outNum : ℝ) / outDen) := by
  set L := sched.length - 1
  set half := 2 ^ L
  set m := B * (half * q)
  set scale := half * K
  have hscale_pos : (0 : ℝ) < (scale : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by positivity : half ≠ 0)) hK
  have hcert_r : (evalU en ed K sched : ℝ) * (outDen : ℝ) ≤ (outNum : ℝ) * (scale : ℝ) := by
    exact_mod_cast hcert
  apply isEpsilonHalver_of_bool
  intro rev b hk
  set k := subCount b rev 0 (2 * m)
  have hkm : (k : ℝ) * (K : ℝ) ≤ ((B * q : ℕ) : ℝ) * (scale : ℝ) := by
    have hk_r : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
    have hm_r : (m : ℝ) = (half : ℝ) * ((B * q : ℕ) : ℝ) := by push_cast [m]; ring
    have hs_r : (scale : ℝ) = (half : ℝ) * (K : ℝ) := by push_cast [scale]; ring
    nlinarith
  have hu_init : ∀ t ≤ 2 * 1,
      (tailCount rev b (t * m) : ℝ) * (scale : ℝ) ≤ (([scale, scale, 0] : List ℕ).getD t 0 : ℝ) * (k : ℝ) := by
    intro t ht; have htz := tailCount_zero rev b
    match t with
    | 0 =>
      simp only [Nat.zero_mul, htz, List.getD_cons_zero]
      change (k : ℝ) * (scale : ℝ) ≤ (scale : ℝ) * (k : ℝ); linarith
    | 1 =>
      simp only [Nat.one_mul, List.getD_cons_succ, List.getD_cons_zero]
      have hle : (tailCount rev b m : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr ((tailCount_antitone rev b (Nat.zero_le m)).trans_eq htz)
      nlinarith
    | 2 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.cast_zero, zero_mul]
      rw [tailCount_ge_len rev b le_rfl, Nat.cast_zero, zero_mul]
    | _ + 3 => omega
  have hres := brickLevels_sound hed hen hH rev q K L 1 sched (by omega)
    (by rw [Nat.one_mul]) le_rfl b (Nat.cast_nonneg k) hscale_pos.le hkm (by rfl) hu_init half (by omega)
  have hres' : (tailCount rev ((brickNet B H sched q).exec b) m : ℝ) * (scale : ℝ) ≤
      (evalU en ed K sched : ℝ) * (k : ℝ) := by
    simpa only [brickNet, evalU, L, half, m, scale,
      show half * (B * q) = B * (half * q) from by ring] using hres
  have houtDen_pos : (0 : ℝ) < (outDen : ℝ) := Nat.cast_pos.mpr houtDen
  have htail_eq : tailCount rev ((brickNet B H sched q).exec b) m =
      if rev then subCount ((brickNet B H sched q).exec b) true 0 m
      else subCount ((brickNet B H sched q).exec b) false m (2 * m) := by
    cases rev <;> simp only [tailCount, Bool.false_eq_true, ↓reduceIte,
      show 2 * (B * (2 ^ (sched.length - 1) * q)) = 2 * m from rfl,
      show 2 * m - m = m from by omega]
  rw [show (if rev then subCount ((brickNet B H sched q).exec b) true 0 (B * (2 ^ (sched.length - 1) * q))
      else subCount ((brickNet B H sched q).exec b) false (B * (2 ^ (sched.length - 1) * q))
        (2 * (B * (2 ^ (sched.length - 1) * q)))) =
      tailCount rev ((brickNet B H sched q).exec b) m from htail_eq.symm]
  rw [div_mul_eq_mul_div, le_div_iff₀ houtDen_pos]
  exact le_of_mul_le_mul_right (by
    calc (tailCount rev ((brickNet B H sched q).exec b) m : ℝ) * (outDen : ℝ) * (scale : ℝ)
        = (tailCount rev ((brickNet B H sched q).exec b) m : ℝ) * (scale : ℝ) * (outDen : ℝ) := by ring
      _ ≤ (evalU en ed K sched : ℝ) * (k : ℝ) * (outDen : ℝ) := mul_le_mul_of_nonneg_right hres' houtDen_pos.le
      _ = (evalU en ed K sched : ℝ) * (outDen : ℝ) * (k : ℝ) := by ring
      _ ≤ (outNum : ℝ) * (scale : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hcert_r (Nat.cast_nonneg k)
      _ = (outNum : ℝ) * (k : ℝ) * (scale : ℝ) := by ring) hscale_pos

end
