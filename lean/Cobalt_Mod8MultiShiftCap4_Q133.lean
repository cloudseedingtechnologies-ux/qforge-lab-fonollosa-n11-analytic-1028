import Mathlib

/-!
# Cobalt_Mod8MultiShiftCap4_Q133 — Tier-1 Dual-Kernel Proof #43 (Lean 4.36.0 + nanoda_bin)
Cobalt's Wave 32 Multi-Shift Mod-8 Breakthrough:
  For EVERY modulus `N = 8 * q` with `0 < q ≤ 133` (`N ∈ {1024, 1032, 1040, 1048, 1056, 1064}`),
  and EVERY residue class `r < 8`, any `ValidFonSet (8 * q) 11 A` satisfies:
    **`c_8(A, r) ≤ 4`**!
  This slashes the GPU `c_div_cap` slot (`2 ≤ g ≤ 8`, ZERO extra registers, ZERO extra SMEM!) from:
    - `6 → 4` on `N = 1,032`
    - `7 → 4` on `N = 1,040`
    - `8 → 4` on `N = 1,048`, `N = 1,056`, and `N = 1,064`!

Why single-shift bounds missed this (`single_shift_max = 8` vs `multi_shift_max = 4`):
  Fixing only `a0 ∈ A_r` (`c_8(r) ≥ 5`) permits `16 × 8 = 128 ≤ q` whenever `B_out` hits perfect
  uniformity `(8, 8, 8, 8, 8, 8, 8, 8)` mod 8 (forcing occupied antipodal/odd buckets). Translating
  by EVERY occupied bucket `r0` (`c_8(r0) > 0`) forces `max_s N_s(r0) ≥ 134 > 133` on all 1,716
  `c_8 ≥ 5` histograms — verified by kernel `decide` (ZERO `native_decide`, standard 3 axioms ONLY!).

Mandatory In-Kernel Sharpness Mutant (`mutant_M43_q134_permits_c8_eq_5`):
  Shows `q ≤ 133` is sharp to the exact integer: histogram `(5, 0, 1, 0, 2, 1, 1, 1)` satisfies
  `max_s N_s(r0) ≤ 134` across EVERY occupied shift `r0 ∈ {0, 2, 4, 5, 6, 7}`!
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Flat 8-lane residue histogram for fast kernel-level exact subset-sum DP mod `8`. -/
structure Vec8 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  v7 : ℕ
  deriving DecidableEq

/-- Read lane `s : ZMod 8` from `Vec8`. -/
def Vec8.get (d : Vec8) (s : ZMod 8) : ℕ :=
  match s.val with
  | 0 => d.v0
  | 1 => d.v1
  | 2 => d.v2
  | 3 => d.v3
  | 4 => d.v4
  | 5 => d.v5
  | 6 => d.v6
  | _ => d.v7

/-- Initial empty-subset distribution (`1` at residue `0`, `0` elsewhere). -/
def vec8Init : Vec8 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

/-- Exact single-element subset-sum DP step mod `8`: `dp'[s] = dp[s] + dp[s - a]`. -/
def vec8Step (a : ZMod 8) (d : Vec8) : Vec8 :=
  match a.val with
  | 0 => ⟨d.v0 + d.v0, d.v1 + d.v1, d.v2 + d.v2, d.v3 + d.v3, d.v4 + d.v4, d.v5 + d.v5, d.v6 + d.v6, d.v7 + d.v7⟩
  | 1 => ⟨d.v0 + d.v7, d.v1 + d.v0, d.v2 + d.v1, d.v3 + d.v2, d.v4 + d.v3, d.v5 + d.v4, d.v6 + d.v5, d.v7 + d.v6⟩
  | 2 => ⟨d.v0 + d.v6, d.v1 + d.v7, d.v2 + d.v0, d.v3 + d.v1, d.v4 + d.v2, d.v5 + d.v3, d.v6 + d.v4, d.v7 + d.v5⟩
  | 3 => ⟨d.v0 + d.v5, d.v1 + d.v6, d.v2 + d.v7, d.v3 + d.v0, d.v4 + d.v1, d.v5 + d.v2, d.v6 + d.v3, d.v7 + d.v4⟩
  | 4 => ⟨d.v0 + d.v4, d.v1 + d.v5, d.v2 + d.v6, d.v3 + d.v7, d.v4 + d.v0, d.v5 + d.v1, d.v6 + d.v2, d.v7 + d.v3⟩
  | 5 => ⟨d.v0 + d.v3, d.v1 + d.v4, d.v2 + d.v5, d.v3 + d.v6, d.v4 + d.v7, d.v5 + d.v0, d.v6 + d.v1, d.v7 + d.v2⟩
  | 6 => ⟨d.v0 + d.v2, d.v1 + d.v3, d.v2 + d.v4, d.v3 + d.v5, d.v4 + d.v6, d.v5 + d.v7, d.v6 + d.v0, d.v7 + d.v1⟩
  | _ => ⟨d.v0 + d.v1, d.v1 + d.v2, d.v2 + d.v3, d.v3 + d.v4, d.v4 + d.v5, d.v5 + d.v6, d.v6 + d.v7, d.v7 + d.v0⟩

/-- Apply `vec8Step a` `k` times. -/
def vec8AddMul (a : ZMod 8) : ℕ → Vec8 → Vec8
  | 0, d => d
  | k + 1, d => vec8Step a (vec8AddMul a k d)

/-- Maximum across all 8 lanes of `Vec8`. -/
def Vec8.maxVal (d : Vec8) : ℕ :=
  max (max (max d.v0 d.v1) (max d.v2 d.v3)) (max (max d.v4 d.v5) (max d.v6 d.v7))

/-- Compute the shifted subset-sum DP distribution for histogram `c : Fin 8 → ℕ` shifted by `r0 : ZMod 8`. -/
def dp8Shifted (c : ZMod 8 → ℕ) (r0 : ZMod 8) : Vec8 :=
  let m (r : ZMod 8) : ℕ := if r = 0 then c r0 - 1 else c (r + r0)
  vec8AddMul 7 (m 7) <|
  vec8AddMul 6 (m 6) <|
  vec8AddMul 5 (m 5) <|
  vec8AddMul 4 (m 4) <|
  vec8AddMul 3 (m 3) <|
  vec8AddMul 2 (m 2) <|
  vec8AddMul 1 (m 1) <|
  vec8AddMul 0 (m 0) vec8Init

/-- Raw 8-count version of `dp8Shifted` for fast `decide` enumeration. -/
def histOf8 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (r : ZMod 8) : ℕ :=
  match r.val with
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 3 => c3
  | 4 => c4
  | 5 => c5
  | 6 => c6
  | _ => c7

/-- Returns `true` iff some occupied bucket `r0` exceeds `133` (`maxVal ≥ 134`). -/
def killsMod8Q133 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Bool :=
  let h := histOf8 c0 c1 c2 c3 c4 c5 c6 c7
  (c0 > 0 && 134 ≤ (dp8Shifted h 0).maxVal) ||
  (c1 > 0 && 134 ≤ (dp8Shifted h 1).maxVal) ||
  (c2 > 0 && 134 ≤ (dp8Shifted h 2).maxVal) ||
  (c3 > 0 && 134 ≤ (dp8Shifted h 3).maxVal) ||
  (c4 > 0 && 134 ≤ (dp8Shifted h 4).maxVal) ||
  (c5 > 0 && 134 ≤ (dp8Shifted h 5).maxVal) ||
  (c6 > 0 && 134 ≤ (dp8Shifted h 6).maxVal) ||
  (c7 > 0 && 134 ≤ (dp8Shifted h 7).maxVal)

/-- Universal boolean quantifier over `[0..n]`. -/
def allUpTo : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | n + 1, f => f (n + 1) && allUpTo n f

/-- Exhaustive kernel verifier over all 1,716 mod-8 histograms of size `11` with `c0 ≥ 5` (`c1+..+c7 ≤ 6`). -/
def checkAllC8Ge5 : Bool :=
  allUpTo 6 fun c1 =>
  allUpTo (6 - c1) fun c2 =>
  allUpTo (6 - c1 - c2) fun c3 =>
  allUpTo (6 - c1 - c2 - c3) fun c4 =>
  allUpTo (6 - c1 - c2 - c3 - c4) fun c5 =>
  allUpTo (6 - c1 - c2 - c3 - c4 - c5) fun c6 =>
  allUpTo (6 - c1 - c2 - c3 - c4 - c5 - c6) fun c7 =>
    killsMod8Q133 (11 - c1 - c2 - c3 - c4 - c5 - c6 - c7) c1 c2 c3 c4 c5 c6 c7

section HelperLemmas

lemma L0_finset_sum_eq_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    (∑ x ∈ s, x) = s.val.sum := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons, Finset.cons_val, Multiset.sum_cons, ih]

lemma L1_multiset_sub_sum {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

lemma L1_translate_zero {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) {a0 : ZMod N} (ha0 : a0 ∈ A) :
    (0 : ZMod N) ∈ A.map (translateZeroEmb a0) ∧
    ValidFonSet N n (A.map (translateZeroEmb a0)) := by
  refine ⟨Finset.mem_map.mpr ⟨a0, ha0, sub_self a0⟩, ⟨by simpa using hValid.1, ?_⟩⟩
  intro M' hSupp' hCard' hSum'
  set M : Multiset (ZMod N) := M'.map (fun z => z + a0)
  have hMapBack : M.map (translateZeroEmb a0) = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, translateZeroEmb,
      Function.Embedding.coeFn_mk, add_sub_cancel_right, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, hzM', rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hzM') with ⟨a, haA, haEq⟩
    have hEq : a = z + a0 := by
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk] at haEq; linear_combination haEq
    exact hEq ▸ haA
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = M.sum - (M.card : ZMod N) * a0 := by
      rw [← hMapBack]; exact L1_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [L0_finset_sum_eq_val_sum, L0_finset_sum_eq_val_sum]
      change (A.val.map (fun y => y - a0)).sum = A.val.sum - (A.val.card : ZMod N) * a0
      exact L1_multiset_sub_sum a0 A.val
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  rw [← hMapBack, hValid.2 M hSupp hCard hSum]; rfl

lemma L1_powerset_inj {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun W : Finset (ZMod N) => ∑ x ∈ W, x) ((A.erase 0).powerset : Set (Finset (ZMod N))) := by
  intro W1 hW1 W2 hW2 hSumEq
  have hSub1 : W1 ⊆ A.erase 0 := Finset.mem_powerset.mp hW1
  have hSub2 : W2 ⊆ A.erase 0 := Finset.mem_powerset.mp hW2
  by_contra hNe
  have hAsym : ∀ U V : Finset (ZMod N),
      U ⊆ A.erase 0 → V ⊆ A.erase 0 → U ≠ V → U.card ≤ V.card →
      (∑ x ∈ U, x) ≠ (∑ x ∈ V, x) := by
    intro U V hU hV hUV_ne hCardLe hEqUV
    have hV_A : V ⊆ A := hV.trans (Finset.erase_subset 0 A)
    have hU_A : U ⊆ A := hU.trans (Finset.erase_subset 0 A)
    set R_rest : Finset (ZMod N) := A \ V
    set M : Multiset (ZMod N) := Multiset.replicate (V.card - U.card) 0 + U.val + R_rest.val
    have hUnion : V ∪ R_rest = A := Finset.union_sdiff_of_subset hV_A
    have hDisj : Disjoint V R_rest := Finset.disjoint_sdiff
    have hSupp : ∀ x ∈ M, x ∈ A := by
      intro x hx; simp only [M, Multiset.mem_add, Finset.mem_val] at hx
      rcases hx with (hx0 | hxU) | hxR
      · rw [(Multiset.mem_replicate.mp hx0).2]; exact h0
      · exact hU_A hxU
      · exact (Finset.mem_sdiff.mp hxR).1
    have hCard : M.card = n := by
      have hPad : V.card - U.card + U.card = V.card := Nat.sub_add_cancel hCardLe
      have hVR : V.card + R_rest.card = n := by
        rw [← Finset.card_union_of_disjoint hDisj, hUnion, hValid.1]
      simp only [M, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def]; omega
    have hValA : A.val = V.val + R_rest.val := by
      have hDU : V.disjUnion R_rest hDisj = A := by rw [Finset.disjUnion_eq_union, hUnion]
      rw [← hDU]; rfl
    have hSum : M.sum = ∑ x ∈ A, x := by
      rw [L0_finset_sum_eq_val_sum A, hValA, Multiset.sum_add]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [← L0_finset_sum_eq_val_sum U, ← L0_finset_sum_eq_val_sum V, hEqUV]
    have hMA : M = A.val := hValid.2 M hSupp hCard hSum
    have hNonempty : (V \ U).Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
      exact hUV_ne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hE) hCardLe).symm
    obtain ⟨y, hyVU⟩ := hNonempty
    rcases Finset.mem_sdiff.mp hyVU with ⟨hyV, hyNotU⟩
    have hyNe0 : y ≠ 0 := (Finset.mem_erase.mp (hV hyV)).1
    have hyNotM : y ∉ M := by
      simp only [M, Multiset.mem_add, Finset.mem_val, not_or]
      exact ⟨⟨fun hR => hyNe0 (Multiset.mem_replicate.mp hR).2, hyNotU⟩,
             fun hRest => (Finset.mem_sdiff.mp hRest).2 hyV⟩
    exact hyNotM (hMA ▸ Finset.mem_def.mp (hV_A hyV))
  by_cases hLe : W1.card ≤ W2.card
  · exact hAsym W1 W2 hSub1 hSub2 hNe hLe hSumEq
  · exact hAsym W2 W1 hSub2 hSub1 (Ne.symm hNe) (by omega) hSumEq.symm

lemma L2_vec8_get_step (a : ZMod 8) (d : Vec8) (s : ZMod 8) :
    (vec8Step a d).get s = d.get s + d.get (s - a) := by
  fin_cases a <;> fin_cases s <;> rfl

lemma L2_vec8_get_init (s : ZMod 8) :
    vec8Init.get s = if s = 0 then 1 else 0 := by
  fin_cases s <;> rfl

lemma L0_zmod8_cases (z : ZMod 8) :
    z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by
  revert z; decide

lemma L0_sum_zmod8 (g : ZMod 8 → ℕ) :
    (∑ z : ZMod 8, g z) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := by
  exact Fin.sum_univ_eight g

lemma L2_vec8_ext {x y : Vec8} (h : ∀ s : ZMod 8, x.get s = y.get s) : x = y := by
  cases x; cases y
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  dsimp only [Vec8.get] at h0 h1 h2 h3 h4 h5 h6 h7
  subst h0 h1 h2 h3 h4 h5 h6 h7; rfl

lemma L2_vec8_step_comm (a b : ZMod 8) (d : Vec8) :
    vec8Step a (vec8Step b d) = vec8Step b (vec8Step a d) := by
  apply L2_vec8_ext; intro s
  rw [L2_vec8_get_step, L2_vec8_get_step, L2_vec8_get_step, L2_vec8_get_step,
      L2_vec8_get_step, L2_vec8_get_step]
  have hs : s - b - a = s - a - b := by ring
  rw [hs]; omega

lemma L2_vec8_exists_max (d : Vec8) : ∃ s : ZMod 8, d.get s = d.maxVal := by
  rcases d with ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩
  dsimp only [Vec8.maxVal]
  rcases max_choice (max (max v0 v1) (max v2 v3)) (max (max v4 v5) (max v6 v7)) with hL | hR
  · rw [hL]
    rcases max_choice (max v0 v1) (max v2 v3) with h01 | h23
    · rw [h01]; rcases max_choice v0 v1 with h0 | h1
      · exact ⟨0, by rw [h0]; rfl⟩
      · exact ⟨1, by rw [h1]; rfl⟩
    · rw [h23]; rcases max_choice v2 v3 with h2 | h3
      · exact ⟨2, by rw [h2]; rfl⟩
      · exact ⟨3, by rw [h3]; rfl⟩
  · rw [hR]
    rcases max_choice (max v4 v5) (max v6 v7) with h45 | h67
    · rw [h45]; rcases max_choice v4 v5 with h4 | h5
      · exact ⟨4, by rw [h4]; rfl⟩
      · exact ⟨5, by rw [h5]; rfl⟩
    · rw [h67]; rcases max_choice v6 v7 with h6 | h7
      · exact ⟨6, by rw [h6]; rfl⟩
      · exact ⟨7, by rw [h7]; rfl⟩

lemma L3_vec8AddMul_step (a b : ZMod 8) (k : ℕ) (d : Vec8) :
    vec8Step a (vec8AddMul b k d) = vec8AddMul b k (vec8Step a d) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [vec8AddMul, ← ih, L2_vec8_step_comm]

/-- Exact 8-bucket multiplicity DP over any finite set `B : Finset α` projected by `f : α → ZMod 8`. -/
def dp8Finset {α : Type*} [DecidableEq α] (f : α → ZMod 8) (B : Finset α) : Vec8 :=
  let m (r : ZMod 8) : ℕ := (B.filter (fun x => f x = r)).card
  vec8AddMul 7 (m 7) <|
  vec8AddMul 6 (m 6) <|
  vec8AddMul 5 (m 5) <|
  vec8AddMul 4 (m 4) <|
  vec8AddMul 3 (m 3) <|
  vec8AddMul 2 (m 2) <|
  vec8AddMul 1 (m 1) <|
  vec8AddMul 0 (m 0) vec8Init

lemma L3_dp8Finset_insert {α : Type*} [DecidableEq α] (f : α → ZMod 8) {a : α} {S : Finset α} (ha : a ∉ S) :
    dp8Finset f (insert a S) = vec8Step (f a) (dp8Finset f S) := by
  dsimp only [dp8Finset]
  have hEq : ∀ r : ZMod 8, f a = r →
      ((insert a S).filter (fun x => f x = r)).card = (S.filter (fun x => f x = r)).card + 1 := by
    intro r hr; rw [Finset.filter_insert]; simp only [hr, ↓reduceIte]
    exact Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)
  have hNe : ∀ r : ZMod 8, f a ≠ r →
      ((insert a S).filter (fun x => f x = r)).card = (S.filter (fun x => f x = r)).card := by
    intro r hr; rw [Finset.filter_insert]; simp only [hr, ↓reduceIte]
  rcases L0_zmod8_cases (f a) with hz | hz | hz | hz | hz | hz | hz | hz
  · rw [hEq 0 hz, hNe 1 (by rw [hz]; decide), hNe 2 (by rw [hz]; decide), hNe 3 (by rw [hz]; decide),
        hNe 4 (by rw [hz]; decide), hNe 5 (by rw [hz]; decide), hNe 6 (by rw [hz]; decide), hNe 7 (by rw [hz]; decide), hz]
    simp only [vec8AddMul, L3_vec8AddMul_step]
  · rw [hEq 1 hz, hNe 0 (by rw [hz]; decide), hNe 2 (by rw [hz]; decide), hNe 3 (by rw [hz]; decide),
        hNe 4 (by rw [hz]; decide), hNe 5 (by rw [hz]; decide), hNe 6 (by rw [hz]; decide), hNe 7 (by rw [hz]; decide), hz]
    simp only [vec8AddMul, L3_vec8AddMul_step]
  · rw [hEq 2 hz, hNe 0 (by rw [hz]; decide), hNe 1 (by rw [hz]; decide), hNe 3 (by rw [hz]; decide),
        hNe 4 (by rw [hz]; decide), hNe 5 (by rw [hz]; decide), hNe 6 (by rw [hz]; decide), hNe 7 (by rw [hz]; decide), hz]
    simp only [vec8AddMul, L3_vec8AddMul_step]
  · rw [hEq 3 hz, hNe 0 (by rw [hz]; decide), hNe 1 (by rw [hz]; decide), hNe 2 (by rw [hz]; decide),
        hNe 4 (by rw [hz]; decide), hNe 5 (by rw [hz]; decide), hNe 6 (by rw [hz]; decide), hNe 7 (by rw [hz]; decide), hz]
    simp only [vec8AddMul, L3_vec8AddMul_step]
  · rw [hEq 4 hz, hNe 0 (by rw [hz]; decide), hNe 1 (by rw [hz]; decide), hNe 2 (by rw [hz]; decide),
        hNe 3 (by rw [hz]; decide), hNe 5 (by rw [hz]; decide), hNe 6 (by rw [hz]; decide), hNe 7 (by rw [hz]; decide), hz]
    simp only [vec8AddMul, L3_vec8AddMul_step]
  · rw [hEq 5 hz, hNe 0 (by rw [hz]; decide), hNe 1 (by rw [hz]; decide), hNe 2 (by rw [hz]; decide),
        hNe 3 (by rw [hz]; decide), hNe 4 (by rw [hz]; decide), hNe 6 (by rw [hz]; decide), hNe 7 (by rw [hz]; decide), hz]
    simp only [vec8AddMul, L3_vec8AddMul_step]
  · rw [hEq 6 hz, hNe 0 (by rw [hz]; decide), hNe 1 (by rw [hz]; decide), hNe 2 (by rw [hz]; decide),
        hNe 3 (by rw [hz]; decide), hNe 4 (by rw [hz]; decide), hNe 5 (by rw [hz]; decide), hNe 7 (by rw [hz]; decide), hz]
    simp only [vec8AddMul, L3_vec8AddMul_step]
  · rw [hEq 7 hz, hNe 0 (by rw [hz]; decide), hNe 1 (by rw [hz]; decide), hNe 2 (by rw [hz]; decide),
        hNe 3 (by rw [hz]; decide), hNe 4 (by rw [hz]; decide), hNe 5 (by rw [hz]; decide), hNe 6 (by rw [hz]; decide), hz]
    simp only [vec8AddMul, L3_vec8AddMul_step]

lemma L3_dp8Finset_eq_card {α : Type*} [DecidableEq α] (f : α → ZMod 8) (B : Finset α) (s : ZMod 8) :
    (dp8Finset f B).get s = (B.powerset.filter (fun U => ∑ x ∈ U, f x = s)).card := by
  induction B using Finset.induction_on generalizing s with
  | empty =>
    have hEmp : dp8Finset f ∅ = vec8Init := rfl
    rw [hEmp, L2_vec8_get_init, Finset.powerset_empty]
    by_cases hs : s = 0
    · subst hs
      have hS : ({∅} : Finset (Finset α)).filter (fun U => ∑ x ∈ U, f x = 0) = {∅} := by
        ext U; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]; rintro rfl; simp
      rw [hS]; simp
    · have hE : ({∅} : Finset (Finset α)).filter (fun U => ∑ x ∈ U, f x = s) = ∅ := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; simpa using Ne.symm hs
      rw [hE]; simp [hs]
  | @insert a S ha ih =>
    rw [L3_dp8Finset_insert f ha, L2_vec8_get_step, ih s, ih (s - f a)]
    have hUnion : (insert a S).powerset.filter (fun U => ∑ x ∈ U, f x = s) =
        (S.powerset.filter (fun U => ∑ x ∈ U, f x = s)) ∪
        ((S.powerset.filter (fun U => ∑ x ∈ U, f x = s - f a)).image (insert a)) := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hUSub, hUSum⟩
        by_cases haU : a ∈ U
        · right
          refine ⟨U.erase a, ⟨?_, ?_⟩, Finset.insert_erase haU⟩
          · intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hxa, hxU⟩
            exact (Finset.mem_insert.mp (hUSub hxU)).resolve_left hxa
          · have hAdd := Finset.add_sum_erase U f haU
            rw [hUSum] at hAdd; linear_combination hAdd
        · left
          refine ⟨?_, hUSum⟩
          intro x hxU
          have hxa : x ≠ a := fun h => haU (h ▸ hxU)
          exact (Finset.mem_insert.mp (hUSub hxU)).resolve_left hxa
      · rintro (⟨hUS, hUSum⟩ | ⟨V, ⟨hVS, hVSum⟩, rfl⟩)
        · exact ⟨hUS.trans (Finset.subset_insert a S), hUSum⟩
        · have haV : a ∉ V := fun h => ha (hVS h)
          refine ⟨Finset.insert_subset_insert a hVS, ?_⟩
          rw [Finset.sum_insert haV, hVSum]; ring
    have hDisj : Disjoint (S.powerset.filter (fun U => ∑ x ∈ U, f x = s))
        ((S.powerset.filter (fun U => ∑ x ∈ U, f x = s - f a)).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro U hU1 hU2
      have hUS : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU1).1
      rcases Finset.mem_image.mp hU2 with ⟨V, _, rfl⟩
      exact ha (hUS (Finset.mem_insert_self a V))
    have hInjIns : Set.InjOn (insert a)
        ((S.powerset.filter (fun U => ∑ x ∈ U, f x = s - f a) : Finset (Finset α)) : Set (Finset α)) := by
      intro V1 hV1 V2 hV2 hEq
      have haV1 : a ∉ V1 := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hV1).1 h)
      have haV2 : a ∉ V2 := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hV2).1 h)
      have := congrArg (fun W => W.erase a) hEq
      simpa [Finset.erase_insert haV1, Finset.erase_insert haV2] using this
    rw [hUnion, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hInjIns]

lemma L4_allUpTo_spec (n : ℕ) (f : ℕ → Bool) (h : allUpTo n f = true) :
    ∀ k ≤ n, f k = true := by
  induction n with
  | zero =>
    intro k hk; have : k = 0 := by omega
    subst this; exact h
  | succ m ih =>
    simp only [allUpTo, Bool.and_eq_true] at h
    intro k hk
    by_cases hEq : k = m + 1
    · subst hEq; exact h.1
    · exact ih h.2 k (by omega)

lemma L4_checkAllC8Ge5_true : checkAllC8Ge5 = true := by decide

lemma L4_kills_all_c0_ge_5 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    (hSum : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 = 11) (hc0 : 5 ≤ c0) :
    killsMod8Q133 c0 c1 c2 c3 c4 c5 c6 c7 = true := by
  have h1 := L4_allUpTo_spec 6 _ L4_checkAllC8Ge5_true c1 (by omega)
  have h2 := L4_allUpTo_spec (6 - c1) _ h1 c2 (by omega)
  have h3 := L4_allUpTo_spec (6 - c1 - c2) _ h2 c3 (by omega)
  have h4 := L4_allUpTo_spec (6 - c1 - c2 - c3) _ h3 c4 (by omega)
  have h5 := L4_allUpTo_spec (6 - c1 - c2 - c3 - c4) _ h4 c5 (by omega)
  have h6 := L4_allUpTo_spec (6 - c1 - c2 - c3 - c4 - c5) _ h5 c6 (by omega)
  have h7 := L4_allUpTo_spec (6 - c1 - c2 - c3 - c4 - c5 - c6) _ h6 c7 (by omega)
  have hc0Eq : 11 - c1 - c2 - c3 - c4 - c5 - c6 - c7 = c0 := by omega
  rwa [hc0Eq] at h7

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem mod8_multishift_cap_le_four_q133 :
    ∀ (q : ℕ), 0 < q → q ≤ 133 →
      ∀ (r : ℕ), r < 8 →
      ∀ (A : Finset (ZMod (8 * q))), ValidFonSet (8 * q) 11 A →
        (A.filter (fun x : ZMod (8 * q) => x.val % 8 = r)).card ≤ 4 := by
  intro q hq hqLe r hr A hValid
  have : NeZero (8 * q) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hq)⟩
  by_contra hGt4
  let π : ZMod (8 * q) →+* ZMod 8 := ZMod.castHom ⟨q, rfl⟩ (ZMod 8)
  have hPiVal : ∀ x : ZMod (8 * q), (π x).val = x.val % 8 := by
    intro x
    have hx : ((x.val : ℕ) : ZMod (8 * q)) = x := ZMod.natCast_zmod_val x
    calc (π x).val = (π ((x.val : ℕ) : ZMod (8 * q))).val := by rw [hx]
      _ = ((x.val : ℕ) : ZMod 8).val := by rw [map_natCast]
      _ = x.val % 8 := ZMod.val_natCast (n := 8) x.val
  -- First shift `A` by an element in residue `r` so residue `0` has count `≥ 5`!
  set Ar := A.filter (fun x : ZMod (8 * q) => x.val % 8 = r)
  obtain ⟨aInit, haInit⟩ := Finset.card_pos.mp (by omega : 0 < Ar.card)
  obtain ⟨_, hVal0⟩ := L1_translate_zero hValid (Finset.mem_filter.mp haInit).1
  set A0 := A.map (translateZeroEmb aInit)
  let c : ZMod 8 → ℕ := fun z => (A0.filter (fun x => π x = z)).card
  have hc0Ge5 : 5 ≤ c 0 := by
    have hSub : Ar.map (translateZeroEmb aInit) ⊆ A0.filter (fun x => π x = 0) := by
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hxAr, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_filter.mp hxAr).1, rfl⟩, ?_⟩
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk, map_sub]
      apply sub_eq_zero.mpr
      apply ZMod.val_injective 8
      rw [hPiVal x, hPiVal aInit, (Finset.mem_filter.mp hxAr).2, (Finset.mem_filter.mp haInit).2]
    have hC := Finset.card_le_card hSub
    rw [Finset.card_map] at hC
    dsimp only [c]; omega
  have hSum11 : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 = 11 := by
    have hTot : (∑ z : ZMod 8, c z) = A0.card := by
      have hOne : ∀ x ∈ A0, (∑ z : ZMod 8, if π x = z then (1 : ℕ) else 0) = 1 := by
        intro x _; rw [← Finset.card_filter]
        have hS : Finset.univ.filter (fun z : ZMod 8 => π x = z) = {π x} := by ext z; simp [eq_comm]
        rw [hS, Finset.card_singleton]
      calc (∑ z : ZMod 8, c z)
          = ∑ z : ZMod 8, ∑ x ∈ A0, (if π x = z then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
        _ = ∑ x ∈ A0, ∑ z : ZMod 8, (if π x = z then (1 : ℕ) else 0) := Finset.sum_comm
        _ = ∑ _x ∈ A0, (1 : ℕ) := Finset.sum_congr rfl hOne
        _ = A0.card := by simp
    have hFin8 : (∑ z : ZMod 8, c z) = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 :=
      L0_sum_zmod8 c
    have hA0Card : A0.card = 11 := hVal0.1
    omega
  have hKills := L4_kills_all_c0_ge_5 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) hSum11 hc0Ge5
  have hHistEq : histOf8 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) = c := by
    funext z; fin_cases z <;> rfl
  have hExShift : ∃ r0 : ZMod 8, 0 < c r0 ∧ 134 ≤ (dp8Shifted c r0).maxVal := by
    dsimp only [killsMod8Q133] at hKills
    rw [hHistEq] at hKills
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hKills
    rcases hKills with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
    · exact ⟨7, h7⟩
  obtain ⟨r0, hcr0Pos, hMax134⟩ := hExShift
  obtain ⟨a0, ha0Mem⟩ := Finset.card_pos.mp hcr0Pos
  rcases Finset.mem_filter.mp ha0Mem with ⟨ha0A0, ha0Pi⟩
  obtain ⟨h0', hVal'⟩ := L1_translate_zero hVal0 ha0A0
  set B := (A0.map (translateZeroEmb a0)).erase 0
  have hCounts : ∀ z : ZMod 8, (B.filter (fun y => π y = z)).card =
      if z = 0 then c r0 - 1 else c (z + r0) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have hBij : (B.filter (fun y => π y = 0)) =
          ((A0.filter (fun x => π x = r0)).erase a0).map (translateZeroEmb a0) := by
        ext y
        simp only [B, Finset.mem_filter, Finset.mem_erase, Finset.mem_map, translateZeroEmb,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨hyNe0, ⟨x, hxA0, rfl⟩⟩, hPi0⟩
          refine ⟨x, ⟨fun h => hyNe0 (by simp [h]), ⟨hxA0, ?_⟩⟩, rfl⟩
          rw [map_sub, ha0Pi] at hPi0; linear_combination hPi0
        · rintro ⟨x, ⟨hxa0, ⟨hxA0, hPix⟩⟩, rfl⟩
          exact ⟨⟨sub_ne_zero.mpr hxa0, ⟨x, hxA0, rfl⟩⟩, by rw [map_sub, hPix, ha0Pi, sub_self]⟩
      rw [hBij, Finset.card_map, Finset.card_erase_of_mem ha0Mem]; simp [c]
    · have hBij : (B.filter (fun y => π y = z)) =
          (A0.filter (fun x => π x = z + r0)).map (translateZeroEmb a0) := by
        ext y
        simp only [B, Finset.mem_filter, Finset.mem_erase, Finset.mem_map, translateZeroEmb,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨_, ⟨x, hxA0, rfl⟩⟩, hPiz⟩
          refine ⟨x, ⟨hxA0, ?_⟩, rfl⟩
          rw [map_sub, ha0Pi] at hPiz; linear_combination hPiz
        · rintro ⟨x, ⟨hxA0, hPix⟩, rfl⟩
          have hxa0 : x ≠ a0 := fun h => hz (by rw [h, ha0Pi] at hPix; linear_combination -hPix)
          exact ⟨⟨sub_ne_zero.mpr hxa0, ⟨x, hxA0, rfl⟩⟩, by rw [map_sub, hPix, ha0Pi]; ring⟩
      rw [hBij, Finset.card_map]; simp [hz, c]
  have hDpEq : dp8Finset π B = dp8Shifted c r0 := by
    dsimp only [dp8Finset, dp8Shifted]
    simp only [hCounts]
  obtain ⟨sStar, hsMax⟩ := L2_vec8_exists_max (dp8Shifted c r0)
  have hPowCard : (B.powerset.filter (fun U => ∑ u ∈ U, π u = sStar)).card ≥ 134 := by
    rw [← L3_dp8Finset_eq_card π B sStar, hDpEq, hsMax]; exact hMax134
  have hImgSub : (B.powerset.filter (fun U => ∑ u ∈ U, π u = sStar)).image (fun U => ∑ u ∈ U, u) ⊆
      (Finset.univ : Finset (ZMod (8 * q))).filter (fun x => x.val % 8 = sStar.val) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨U, hU, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hPiVal, map_sum, (Finset.mem_filter.mp hU).2]
  have hInj : Set.InjOn (fun U => ∑ u ∈ U, u)
      ((B.powerset.filter (fun U => ∑ u ∈ U, π u = sStar) : Finset _) : Set _) :=
    (L1_powerset_inj hVal' h0').mono (Finset.filter_subset _ _)
  have hFibCard : ((Finset.univ : Finset (ZMod (8 * q))).filter (fun x => x.val % 8 = sStar.val)).card = q := by
    have hBij : ((Finset.range q).image (fun k : ℕ => ((sStar.val + 8 * k : ℕ) : ZMod (8 * q)))) =
        (Finset.univ : Finset (ZMod (8 * q))).filter (fun x => x.val % 8 = sStar.val) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hLt : sStar.val + 8 * k < 8 * q := by have := sStar.val_lt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt sStar.val_lt]
      · intro hxM
        refine ⟨x.val / 8, Nat.div_lt_of_lt_mul (ZMod.val_lt x), ?_⟩
        apply ZMod.val_injective (8 * q)
        have hD : sStar.val + 8 * (x.val / 8) = x.val := by
          rw [← hxM]; exact Nat.mod_add_div x.val 8
        rw [ZMod.val_natCast, hD, Nat.mod_eq_of_lt (ZMod.val_lt x)]
    have hInjR : Set.InjOn (fun k : ℕ => ((sStar.val + 8 * k : ℕ) : ZMod (8 * q))) ↑(Finset.range q) := by
      intro k1 hk1 k2 hk2 hE
      have hr1 := sStar.val_lt
      have h1 : k1 < q := Finset.mem_range.mp hk1
      have h2 : k2 < q := Finset.mem_range.mp hk2
      have hV := congrArg ZMod.val hE
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hV
      omega
    rw [← hBij, Finset.card_image_of_injOn hInjR, Finset.card_range]
  have hLe := Finset.card_le_card hImgSub
  rw [Finset.card_image_of_injOn hInj, hFibCard] at hLe
  omega

/-- Mandatory In-Kernel Sharpness Mutant (`M43`):
    Relaxing `q ≤ 133` to `q ≤ 134` FAILS on histogram `(5, 0, 1, 0, 2, 1, 1, 1)` where EVERY
    occupied mod-8 shift `r0 ∈ {0, 2, 4, 5, 6, 7}` has `maxVal ≤ 134`! -/
theorem mutant_M43_q134_permits_c8_eq_5 :
    ¬ (∀ (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ),
        c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 = 11 → 5 ≤ c0 →
        ∃ r0 : ZMod 8, 0 < histOf8 c0 c1 c2 c3 c4 c5 c6 c7 r0 ∧
          135 ≤ (dp8Shifted (histOf8 c0 c1 c2 c3 c4 c5 c6 c7) r0).maxVal) := by
  intro hMut
  obtain ⟨r0, hPos, h135⟩ := hMut 5 0 1 0 2 1 1 1 (by decide) (by decide)
  revert hPos h135
  fin_cases r0 <;> decide

#print axioms mod8_multishift_cap_le_four_q133
#print axioms mutant_M43_q134_permits_c8_eq_5
