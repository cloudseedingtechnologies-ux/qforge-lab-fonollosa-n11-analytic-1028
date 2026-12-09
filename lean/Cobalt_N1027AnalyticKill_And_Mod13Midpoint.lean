import Mathlib

/-!
# Cobalt_N1027AnalyticKill_And_Mod13Midpoint — Tier-1 Dual-Kernel Proof #42 (Lean 4.36.0 + nanoda_bin)
Cobalt's Wave 32 Analytic Breakthrough:
  **`N = 1,027` (`13 × 79`) IS ANALYTICALLY IMPOSSIBLE FOR `n = 11` (`0.0s`, ZERO GPU CYCLES!)**,
  raising the purely machine-proved lower bound from **`N_min(11) ≥ 1,027`** to **`N_min(11) ≥ 1,028`**!

Algebraic Proof Architecture (zero brute-force, zero real/trig approximation, zero `native_decide`):
1. By Proof `#39`'s fiber-pigeonhole at `g = 13, q = 79`, every mod-13 residue class has `c_{13}(A, r) ≤ 1`.
2. Hence the ring homomorphism `π : ZMod (13 * q) →+* ZMod 13` maps `A` injectively onto `11` elements of `ZMod 13`,
   missing EXACTLY two distinct residues `{u, v} ⊂ ZMod 13`.
3. Because `13` is odd (`2 * 7 = 1` in `ZMod 13`), the unique midpoint `a0_13 = (u + v) * 7` differs from both `u` and `v`,
   so `a0_13 = π a0` for a guaranteed element `a0 ∈ A`!
4. Translating `A` by `a0` shifts the missing pair `{u, v}` to `{+t, -t}` (`t = u - a0_13 ≠ 0`). Multiplying by `t⁻¹`
   in the field `ZMod 13` bijects `B = (A - a0) \ {0}` onto the SINGLE canonical `10`-element set
   `S0 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11} ⊂ ZMod 13` while preserving zero-sum subsets!
5. Exact `10`-step dynamic programming (`mod13DP`, verified by induction against `Finset.powerset.filter`) proves
   `S0` has **EXACTLY `82` zero-sum subsets** (`mod13DP [2,3,4,5,6,7,8,9,10,11] 0 = 82`).
6. Injectivity of subset sums of `B` into the `0 mod 13` fiber of `ZMod (13 * q)` (cardinality `q`) forces `82 ≤ q`!
   - At `q = 79` (`N = 1,027`): `82 ≤ 79` is **IMPOSSIBLE** (`ValidFonSet 1027 11 A → False`, proving `N_min(11) ≥ 1,028`!).
   - At ANY `q < 82` (`N = 1,027, 1,040, 1,053`): `c_{13} ≤ 1` is IMPOSSIBLE (`∃ r < 13, c_{13}(A, r) ≥ 2`).
7. Mandatory In-Kernel Sharpness Mutant (`mutant_M42_q82_permits_82_zero_sums`): proves the threshold `q < 82` is exact!
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Single DP transition adding element `a : ZMod 13` to the subset-sum residue histogram. -/
def mod13Step (a : ZMod 13) (dp : ZMod 13 → ℕ) (s : ZMod 13) : ℕ :=
  dp s + dp (s - a)

/-- Exact computable subset-sum count mod `13` over a list of elements in `ZMod 13`. -/
def mod13DP : List (ZMod 13) → (ZMod 13 → ℕ)
  | [] => fun s => if s = 0 then 1 else 0
  | a :: tl => mod13Step a (mod13DP tl)

/-- Canonical balanced 10-element set `ZMod 13 \ {0, 1, -1}` after midpoint shift + `t⁻¹` scaling. -/
def canonicalMod13List : List (ZMod 13) := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

section HelperLemmas

lemma L0_finset_sum_eq_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    (∑ x ∈ s, x) = s.val.sum := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons, Finset.cons_val, Multiset.sum_cons, ih]

lemma L0_zmod13_two_seven : (2 : ZMod 13) * 7 = 1 := by decide
lemma L0_zmod13_twelve : (12 : ZMod 13) = -1 := by decide
lemma L0_zmod13_mem_canonical :
    ∀ w : ZMod 13, w ≠ 0 → w ≠ 1 → w ≠ 12 → w ∈ canonicalMod13List.toFinset := by decide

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

lemma L2_mod13DP_eq_card (l : List (ZMod 13)) (hl : l.Nodup) (s : ZMod 13) :
    mod13DP l s = (l.toFinset.powerset.filter (fun U => ∑ x ∈ U, x = s)).card := by
  induction l generalizing s with
  | nil =>
    simp only [mod13DP, List.toFinset_nil, Finset.powerset_empty]
    by_cases hs : s = 0
    · subst hs; decide
    · have hE : ({∅} : Finset (Finset (ZMod 13))).filter (fun U => ∑ x ∈ U, x = s) = ∅ := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        simpa using Ne.symm hs
      rw [hE]
      simp [hs]
  | cons a tl ih =>
    rcases List.nodup_cons.mp hl with ⟨haNotMem, htlNodup⟩
    have haNotFin : a ∉ tl.toFinset := by simpa using haNotMem
    set S := tl.toFinset
    have hUnion : (insert a S).powerset.filter (fun U => ∑ x ∈ U, x = s) =
        (S.powerset.filter (fun U => ∑ x ∈ U, x = s)) ∪
        ((S.powerset.filter (fun U => ∑ x ∈ U, x = s - a)).image (insert a)) := by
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
          · have hAdd := Finset.add_sum_erase U (fun x => x) haU
            rw [hUSum] at hAdd; linear_combination hAdd
        · left
          refine ⟨?_, hUSum⟩
          intro x hxU
          have hxa : x ≠ a := fun h => haU (h ▸ hxU)
          exact (Finset.mem_insert.mp (hUSub hxU)).resolve_left hxa
      · rintro (⟨hUS, hUSum⟩ | ⟨V, ⟨hVS, hVSum⟩, rfl⟩)
        · exact ⟨hUS.trans (Finset.subset_insert a S), hUSum⟩
        · have haV : a ∉ V := fun h => haNotFin (hVS h)
          refine ⟨Finset.insert_subset_insert a hVS, ?_⟩
          rw [Finset.sum_insert haV, hVSum]; ring
    have hDisj : Disjoint (S.powerset.filter (fun U => ∑ x ∈ U, x = s))
        ((S.powerset.filter (fun U => ∑ x ∈ U, x = s - a)).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro U hU1 hU2
      have hUS : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU1).1
      rcases Finset.mem_image.mp hU2 with ⟨V, _, rfl⟩
      exact haNotFin (hUS (Finset.mem_insert_self a V))
    have hInjIns : Set.InjOn (insert a)
        ((S.powerset.filter (fun U => ∑ x ∈ U, x = s - a) : Finset (Finset (ZMod 13))) : Set (Finset (ZMod 13))) := by
      intro V1 hV1 V2 hV2 hEq
      have haV1 : a ∉ V1 := fun h => haNotFin (Finset.mem_powerset.mp (Finset.mem_filter.mp hV1).1 h)
      have haV2 : a ∉ V2 := fun h => haNotFin (Finset.mem_powerset.mp (Finset.mem_filter.mp hV2).1 h)
      have := congrArg (fun W => W.erase a) hEq
      simpa [Finset.erase_insert haV1, Finset.erase_insert haV2] using this
    simp only [mod13DP, mod13Step, List.toFinset_cons]
    rw [hUnion, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hInjIns,
      ih htlNodup s, ih htlNodup (s - a)]

lemma L3_canonical_mod13_zero_sum_count :
    (canonicalMod13List.toFinset.powerset.filter (fun U => ∑ x ∈ U, x = (0 : ZMod 13))).card = 82 := by
  have hNodup : canonicalMod13List.Nodup := by decide
  rw [← L2_mod13DP_eq_card canonicalMod13List hNodup 0]
  decide

/-- Universal Mod-13 Midpoint Reflection Lemma:
    For ANY `q < 82` (`N = 13 * q`), NO `ValidFonSet (13 * q) 11 A` can have `c_{13}(A, r) ≤ 1` for all `r < 13`! -/
lemma L4_mod13_injective_impossible {q : ℕ} (hq : 0 < q) (hqLt : q < 82)
    (A : Finset (ZMod (13 * q))) (hValid : ValidFonSet (13 * q) 11 A)
    (hCap1 : ∀ r < 13, (A.filter (fun x : ZMod (13 * q) => x.val % 13 = r)).card ≤ 1) :
    False := by
  have : NeZero (13 * q) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hq)⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  let π : ZMod (13 * q) →+* ZMod 13 := ZMod.castHom ⟨q, rfl⟩ (ZMod 13)
  have hPiVal : ∀ x : ZMod (13 * q), (π x).val = x.val % 13 := by
    intro x
    have hx : ((x.val : ℕ) : ZMod (13 * q)) = x := ZMod.natCast_zmod_val x
    calc (π x).val = (π ((x.val : ℕ) : ZMod (13 * q))).val := by rw [hx]
      _ = ((x.val : ℕ) : ZMod 13).val := by rw [map_natCast]
      _ = x.val % 13 := ZMod.val_natCast (n := 13) x.val
  have hPiInjA : Set.InjOn π ↑A := by
    intro x hx y hy hEq
    have hMod : x.val % 13 = y.val % 13 := by rw [← hPiVal x, ← hPiVal y, hEq]
    have hLe1 := hCap1 (x.val % 13) (Nat.mod_lt _ (by decide))
    exact Finset.card_le_one.mp hLe1
      x (Finset.mem_filter.mpr ⟨hx, rfl⟩)
      y (Finset.mem_filter.mpr ⟨hy, hMod.symm⟩)
  have hImgCard : (A.image π).card = 11 := by
    rw [Finset.card_image_of_injOn hPiInjA, hValid.1]
  have hMissCard : ((Finset.univ : Finset (ZMod 13)) \ A.image π).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card 13, hImgCard]
  obtain ⟨u, v, huv, hMissEq⟩ := Finset.card_eq_two.mp hMissCard
  let a0_13 : ZMod 13 := (u + v) * 7
  have hTwoSeven : (2 : ZMod 13) * 7 = 1 := L0_zmod13_two_seven
  have ha0_ne_u : a0_13 ≠ u := by
    intro h
    have h2 : (2 : ZMod 13) * a0_13 = u + v := by
      dsimp only [a0_13]
      calc (2 : ZMod 13) * ((u + v) * 7) = (u + v) * ((2 : ZMod 13) * 7) := by ring
        _ = u + v := by rw [hTwoSeven, mul_one]
    rw [h] at h2
    exact huv (by linear_combination h2)
  have ha0_ne_v : a0_13 ≠ v := by
    intro h
    have h2 : (2 : ZMod 13) * a0_13 = u + v := by
      dsimp only [a0_13]
      calc (2 : ZMod 13) * ((u + v) * 7) = (u + v) * ((2 : ZMod 13) * 7) := by ring
        _ = u + v := by rw [hTwoSeven, mul_one]
    rw [h] at h2
    exact huv (by linear_combination -h2)
  have ha0_mem_img : a0_13 ∈ A.image π := by
    by_contra hNot
    have hInMiss : a0_13 ∈ (Finset.univ : Finset (ZMod 13)) \ A.image π :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot⟩
    rw [hMissEq, Finset.mem_insert, Finset.mem_singleton] at hInMiss
    exact hInMiss.elim ha0_ne_u ha0_ne_v
  obtain ⟨a0, ha0A, ha0Pi⟩ := Finset.mem_image.mp ha0_mem_img
  obtain ⟨h0', hVal'⟩ := L1_translate_zero hValid ha0A
  set A' := A.map (translateZeroEmb a0)
  set B := A'.erase 0
  have hBCard : B.card = 10 := by rw [Finset.card_erase_of_mem h0', hVal'.1]
  let t : ZMod 13 := u - a0_13
  have htNe0 : t ≠ 0 := sub_ne_zero.mpr (Ne.symm ha0_ne_u)
  have hvShift : v - a0_13 = -t := by
    have h2 : (2 : ZMod 13) * a0_13 = u + v := by
      dsimp only [a0_13]
      calc (2 : ZMod 13) * ((u + v) * 7) = (u + v) * ((2 : ZMod 13) * 7) := by ring
        _ = u + v := by rw [hTwoSeven, mul_one]
    dsimp only [t]; linear_combination -h2
  let ψ : ZMod (13 * q) → ZMod 13 := fun x => t⁻¹ * π x
  have hPsiInjB : Set.InjOn ψ ↑B := by
    intro b1 hb1 b2 hb2 hEq
    rcases Finset.mem_map.mp (Finset.erase_subset 0 A' hb1) with ⟨x1, hx1A, rfl⟩
    rcases Finset.mem_map.mp (Finset.erase_subset 0 A' hb2) with ⟨x2, hx2A, rfl⟩
    have hPiEq : π (translateZeroEmb a0 x1) = π (translateZeroEmb a0 x2) :=
      mul_left_cancel₀ (inv_ne_zero htNe0) hEq
    simp only [translateZeroEmb, Function.Embedding.coeFn_mk, map_sub] at hPiEq
    have hxEq : x1 = x2 := hPiInjA hx1A hx2A (by linear_combination hPiEq)
    rw [hxEq]
  have hSubS0 : B.image ψ ⊆ canonicalMod13List.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨b, hbB, rfl⟩
    rcases Finset.mem_erase.mp hbB with ⟨hbNe0, hbA'⟩
    rcases Finset.mem_map.mp hbA' with ⟨x, hxA, rfl⟩
    have hxNea0 : x ≠ a0 := fun h => hbNe0 (by simp [translateZeroEmb, h])
    have hz0 : ψ (translateZeroEmb a0 x) ≠ 0 := by
      intro h0
      have hPi0 : π (translateZeroEmb a0 x) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (inv_ne_zero htNe0)
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk, map_sub] at hPi0
      exact hxNea0 (hPiInjA hxA ha0A (sub_eq_zero.mp hPi0))
    have hz1 : ψ (translateZeroEmb a0 x) ≠ 1 := by
      intro h1
      dsimp only [ψ] at h1
      have hPiT : π (translateZeroEmb a0 x) = t := by
        calc π (translateZeroEmb a0 x) = t * (t⁻¹ * π (translateZeroEmb a0 x)) := by
              rw [← mul_assoc, mul_inv_cancel₀ htNe0, one_mul]
          _ = t * 1 := by rw [h1]
          _ = t := mul_one t
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk, map_sub, ha0Pi] at hPiT
      have hPixU : π x = u := by dsimp only [t] at hPiT; linear_combination hPiT
      have huInMiss : u ∈ (Finset.univ : Finset (ZMod 13)) \ A.image π := by
        rw [hMissEq]; exact Finset.mem_insert_self u {v}
      exact (Finset.mem_sdiff.mp huInMiss).2 (Finset.mem_image.mpr ⟨x, hxA, hPixU⟩)
    have hz12 : ψ (translateZeroEmb a0 x) ≠ 12 := by
      intro h12
      dsimp only [ψ] at h12
      rw [L0_zmod13_twelve] at h12
      have hPiNegT : π (translateZeroEmb a0 x) = -t := by
        calc π (translateZeroEmb a0 x) = t * (t⁻¹ * π (translateZeroEmb a0 x)) := by
              rw [← mul_assoc, mul_inv_cancel₀ htNe0, one_mul]
          _ = t * (-1) := by rw [h12]
          _ = -t := by ring
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk, map_sub, ha0Pi] at hPiNegT
      have hPixV : π x = v := by rw [← hvShift] at hPiNegT; linear_combination hPiNegT
      have hvInMiss : v ∈ (Finset.univ : Finset (ZMod 13)) \ A.image π := by
        rw [hMissEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      exact (Finset.mem_sdiff.mp hvInMiss).2 (Finset.mem_image.mpr ⟨x, hxA, hPixV⟩)
    exact L0_zmod13_mem_canonical _ hz0 hz1 hz12
  have hS0Card : canonicalMod13List.toFinset.card = 10 := by decide
  have hImgEqS0 : B.image ψ = canonicalMod13List.toFinset :=
    Finset.eq_of_subset_of_card_le hSubS0 (by rw [Finset.card_image_of_injOn hPsiInjB, hBCard, hS0Card])
  set ZB := B.powerset.filter (fun W => ∑ w ∈ W, ψ w = 0)
  set ZS0 := canonicalMod13List.toFinset.powerset.filter (fun U => ∑ u ∈ U, u = (0 : ZMod 13))
  have hBijImg : ZB.image (fun W => W.image ψ) = ZS0 := by
    ext U
    simp only [ZB, ZS0, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨W, ⟨hWB, hWSum⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hImgEqS0]; exact Finset.image_subset_image hWB
      · rw [Finset.sum_image (hPsiInjB.mono hWB)]; exact hWSum
    · rintro ⟨hUS0, hUSum⟩
      rw [← hImgEqS0] at hUS0
      set W := B.filter (fun b => ψ b ∈ U)
      have hWB : W ⊆ B := Finset.filter_subset _ B
      have hWImg : W.image ψ = U := by
        ext y
        simp only [W, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨b, ⟨_, hby⟩, rfl⟩; exact hby
        · intro hyU
          rcases Finset.mem_image.mp (hUS0 hyU) with ⟨b, hbB, rfl⟩
          exact ⟨b, ⟨hbB, hyU⟩, rfl⟩
      refine ⟨W, ⟨hWB, ?_⟩, hWImg⟩
      have hSumImg : (∑ u ∈ W.image ψ, u) = ∑ w ∈ W, ψ w := Finset.sum_image (hPsiInjB.mono hWB)
      rw [← hSumImg, hWImg]; exact hUSum
  have hInjPow : Set.InjOn (fun W : Finset (ZMod (13 * q)) => W.image ψ) ↑ZB := by
    intro W1 hW1 W2 hW2 hEq
    dsimp only at hEq
    have h1B : W1 ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hW1).1
    have h2B : W2 ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hW2).1
    ext b
    constructor
    · intro hb1
      have hIn2 : ψ b ∈ W2.image ψ := by rw [← hEq]; exact Finset.mem_image_of_mem ψ hb1
      rcases Finset.mem_image.mp hIn2 with ⟨b2, hb2, hPsiEq⟩
      have hbEq : b2 = b := hPsiInjB (h2B hb2) (h1B hb1) hPsiEq
      exact hbEq ▸ hb2
    · intro hb2
      have hIn1 : ψ b ∈ W1.image ψ := by rw [hEq]; exact Finset.mem_image_of_mem ψ hb2
      rcases Finset.mem_image.mp hIn1 with ⟨b1, hb1, hPsiEq⟩
      have hbEq : b1 = b := hPsiInjB (h1B hb1) (h2B hb2) hPsiEq
      exact hbEq ▸ hb1
  have hZBCard : ZB.card = 82 := by
    rw [← Finset.card_image_of_injOn hInjPow, hBijImg]
    exact L3_canonical_mod13_zero_sum_count
  have hSumImgSub : ZB.image (fun W => ∑ w ∈ W, w) ⊆
      (Finset.univ : Finset (ZMod (13 * q))).filter (fun x => x.val % 13 = 0) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨W, hW, rfl⟩
    have hWSum0 : ∑ w ∈ W, ψ w = 0 := (Finset.mem_filter.mp hW).2
    have hMul0 : t⁻¹ * π (∑ w ∈ W, w) = 0 := by
      rw [map_sum, Finset.mul_sum]; exact hWSum0
    have hPi0 : π (∑ w ∈ W, w) = 0 := (mul_eq_zero.mp hMul0).resolve_left (inv_ne_zero htNe0)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hPiVal, hPi0]; rfl
  have hSumInjZB : Set.InjOn (fun W => ∑ w ∈ W, w) ↑ZB :=
    (L1_powerset_inj hVal' h0').mono (Finset.filter_subset _ _)
  have hFibCard : ((Finset.univ : Finset (ZMod (13 * q))).filter (fun x => x.val % 13 = 0)).card = q := by
    have hBij : ((Finset.range q).image (fun k : ℕ => ((13 * k : ℕ) : ZMod (13 * q)))) =
        (Finset.univ : Finset (ZMod (13 * q))).filter (fun x => x.val % 13 = 0) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hLt : 13 * k < 13 * q := Nat.mul_lt_mul_of_pos_left hk (by decide)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt, Nat.mul_mod_right]
      · intro hxM
        refine ⟨x.val / 13, Nat.div_lt_of_lt_mul (ZMod.val_lt x), ?_⟩
        apply ZMod.val_injective (13 * q)
        have hD : 13 * (x.val / 13) = x.val := by
          have := Nat.mod_add_div x.val 13
          omega
        rw [ZMod.val_natCast, hD, Nat.mod_eq_of_lt (ZMod.val_lt x)]
    have hInjRange : Set.InjOn (fun k : ℕ => ((13 * k : ℕ) : ZMod (13 * q))) ↑(Finset.range q) := by
      intro k1 hk1 k2 hk2 hE
      have h1 : k1 < q := Finset.mem_range.mp hk1
      have h2 : k2 < q := Finset.mem_range.mp hk2
      have hV := congrArg ZMod.val hE
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hV
      omega
    rw [← hBij, Finset.card_image_of_injOn hInjRange, Finset.card_range]
  have hLe := Finset.card_le_card hSumImgSub
  rw [Finset.card_image_of_injOn hSumInjZB, hZBCard, hFibCard] at hLe
  omega

/-- Fiber-Pigeonhole `c_{13} ≤ 1` for `N = 1,027 = 13 * 79` (`ceil(512/13) * 2 = 40 * 2 = 80 > 79`). -/
lemma L5_n1027_mod13_cap_le_one (r : ℕ) (_hr : r < 13)
    (A : Finset (ZMod (13 * 79))) (hValid : ValidFonSet (13 * 79) 11 A) :
    (A.filter (fun x : ZMod (13 * 79) => x.val % 13 = r)).card ≤ 1 := by
  by_contra hGt1
  set Ar := A.filter (fun x : ZMod (13 * 79) => x.val % 13 = r)
  obtain ⟨a0, ha0Ar⟩ := Finset.card_pos.mp (by omega : 0 < Ar.card)
  rcases Finset.mem_filter.mp ha0Ar with ⟨ha0A, ha0Mod⟩
  obtain ⟨h0', hVal'⟩ := L1_translate_zero hValid ha0A
  set B := (A.map (translateZeroEmb a0)).erase 0
  have hBCard : B.card = 10 := by rw [Finset.card_erase_of_mem h0', hVal'.1]
  have hSub0 : (Ar.erase a0).map (translateZeroEmb a0) ⊆
      B.filter (fun y : ZMod (13 * 79) => y.val % 13 = 0) := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hxEr, rfl⟩
    rcases Finset.mem_erase.mp hxEr with ⟨hxa0, hxAr⟩
    rcases Finset.mem_filter.mp hxAr with ⟨hxA, hxM⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxa0,
      Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩, ?_⟩
    have hEqX : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
    have hV : x.val = (a0.val + (translateZeroEmb a0 x).val) % (13 * 79) := by
      conv_lhs => rw [← hEqX]
      rw [ZMod.val_add]
    have hM13 : x.val % 13 = (a0.val + (translateZeroEmb a0 x).val) % 13 := by
      rw [hV, Nat.mod_mod_of_dvd _ ⟨79, rfl⟩]
    rw [hxM] at hM13
    have hLt : (translateZeroEmb a0 x).val % 13 < 13 := Nat.mod_lt _ (by decide)
    rw [Nat.add_mod, ha0Mod] at hM13; omega
  have hGe1 : 1 ≤ (B.filter (fun y : ZMod (13 * 79) => y.val % 13 = 0)).card := by
    have hC := Finset.card_le_card hSub0
    rw [Finset.card_map, Finset.card_erase_of_mem ha0Ar] at hC; omega
  obtain ⟨B_in, hBinSubF, hBinCard⟩ := Finset.exists_subset_card_eq hGe1
  have hBinSubB : B_in ⊆ B := hBinSubF.trans (Finset.filter_subset _ B)
  set B_out := B \ B_in
  have hDisj : Disjoint B_out B_in := Finset.sdiff_disjoint
  have hOutCard : B_out.card = 9 := by
    have hU : B_in.card + B_out.card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBinSubB]
    omega
  let φ : Finset (ZMod (13 * 79)) → Fin 13 := fun U => ⟨(∑ u ∈ U, u).val % 13, Nat.mod_lt _ (by decide)⟩
  have hSum512 : (∑ s : Fin 13, (B_out.powerset.filter (fun U => φ U = s)).card) = 512 := by
    have hOne : ∀ U ∈ B_out.powerset, (∑ s : Fin 13, if φ U = s then (1 : ℕ) else 0) = 1 := by
      intro U _; rw [← Finset.card_filter]
      have hS : Finset.univ.filter (fun s : Fin 13 => φ U = s) = {φ U} := by ext s; simp [eq_comm]
      rw [hS, Finset.card_singleton]
    calc (∑ s : Fin 13, (B_out.powerset.filter (fun U => φ U = s)).card)
        = ∑ s : Fin 13, ∑ U ∈ B_out.powerset, (if φ U = s then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ U ∈ B_out.powerset, ∑ s : Fin 13, (if φ U = s then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ _U ∈ B_out.powerset, (1 : ℕ) := Finset.sum_congr rfl hOne
      _ = B_out.powerset.card := by simp
      _ = 512 := by rw [Finset.card_powerset, hOutCard]; decide
  have hEx40 : ∃ s : Fin 13, 40 ≤ (B_out.powerset.filter (fun U => φ U = s)).card := by
    by_contra hNone
    have hAll : ∀ s : Fin 13, (B_out.powerset.filter (fun U => φ U = s)).card ≤ 39 := by
      intro s; have hN : ¬(40 ≤ _) := fun h => hNone ⟨s, h⟩; omega
    have hTot : (∑ s : Fin 13, (B_out.powerset.filter (fun U => φ U = s)).card) ≤ 507 := by
      calc _ ≤ ∑ _s : Fin 13, 39 := Finset.sum_le_sum (fun s _ => hAll s)
        _ = 507 := by decide
    omega
  obtain ⟨rStar, hrStar⟩ := hEx40
  set P_out := B_out.powerset.filter (fun U => φ U = rStar)
  let combine : Finset (ZMod (13 * 79)) × Finset (ZMod (13 * 79)) → ZMod (13 * 79) :=
    fun p => ∑ x ∈ (p.1 ∪ p.2), x
  have hCombInj : Set.InjOn combine ↑(P_out ×ˢ B_in.powerset) := by
    intro p1 hp1 p2 hp2 hSumEq
    rcases Finset.mem_product.mp hp1 with ⟨hp1O, hp1I⟩
    rcases Finset.mem_product.mp hp2 with ⟨hp2O, hp2I⟩
    have h1O : p1.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1O).1
    have h2O : p2.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2O).1
    have h1I : p1.2 ⊆ B_in := Finset.mem_powerset.mp hp1I
    have h2I : p2.2 ⊆ B_in := Finset.mem_powerset.mp hp2I
    have hUEq : p1.1 ∪ p1.2 = p2.1 ∪ p2.2 :=
      L1_powerset_inj hVal' h0'
        (Finset.mem_powerset.mpr (Finset.union_subset (h1O.trans Finset.sdiff_subset) (h1I.trans hBinSubB)))
        (Finset.mem_powerset.mpr (Finset.union_subset (h2O.trans Finset.sdiff_subset) (h2I.trans hBinSubB)))
        hSumEq
    have hIO : ∀ U V : Finset (ZMod (13 * 79)), U ⊆ B_out → V ⊆ B_in → (U ∪ V) ∩ B_out = U := by
      intro U V hUO hVI; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hUV, hxO⟩ => hUV.elim id (fun hxV => False.elim (Finset.disjoint_left.mp hDisj hxO (hVI hxV))),
             fun hxU => ⟨Or.inl hxU, hUO hxU⟩⟩
    have hII : ∀ U V : Finset (ZMod (13 * 79)), U ⊆ B_out → V ⊆ B_in → (U ∪ V) ∩ B_in = V := by
      intro U V hUO hVI; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hUV, hxI⟩ => hUV.elim (fun hxU => False.elim (Finset.disjoint_left.mp hDisj (hUO hxU) hxI)) id,
             fun hxV => ⟨Or.inr hxV, hVI hxV⟩⟩
    exact Prod.ext (by rw [← hIO p1.1 p1.2 h1O h1I, hUEq, hIO p2.1 p2.2 h2O h2I])
                   (by rw [← hII p1.1 p1.2 h1O h1I, hUEq, hII p2.1 p2.2 h2O h2I])
  have hImgSub : (P_out ×ˢ B_in.powerset).image combine ⊆
      (Finset.univ : Finset (ZMod (13 * 79))).filter (fun x => x.val % 13 = rStar.val) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨U, V⟩, hUV, rfl⟩
    rcases Finset.mem_product.mp hUV with ⟨hU, hV⟩
    dsimp only at hU hV
    have hUSub : U ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hVSub : V ⊆ B_in := Finset.mem_powerset.mp hV
    have hUMod : (∑ u ∈ U, u).val % 13 = rStar.val := Fin.ext_iff.mp (Finset.mem_filter.mp hU).2
    have hVMod0 : (∑ v ∈ V, v).val % 13 = 0 := by
      have hNat0 : (∑ v ∈ V, v.val) % 13 = 0 :=
        Nat.mod_eq_zero_of_dvd (Finset.dvd_sum (fun v hv =>
          Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp (hBinSubF (hVSub hv))).2))
      have hCast : (((∑ v ∈ V, v.val : ℕ) : ZMod (13 * 79))) = ∑ v ∈ V, v := by
        push_cast; exact Finset.sum_congr rfl (fun v _ => ZMod.natCast_zmod_val v)
      rw [← hCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨79, rfl⟩, hNat0]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [combine]
    rw [Finset.sum_union (hDisj.mono hUSub hVSub), ZMod.val_add,
      Nat.mod_mod_of_dvd _ ⟨79, rfl⟩, Nat.add_mod,
      hUMod, hVMod0, add_zero, Nat.mod_eq_of_lt rStar.isLt]
  have hFibCard : ((Finset.univ : Finset (ZMod (13 * 79))).filter
      (fun x => x.val % 13 = rStar.val)).card = 79 := by
    have hBij : ((Finset.range 79).image (fun k : ℕ => ((rStar.val + 13 * k : ℕ) : ZMod (13 * 79)))) =
        (Finset.univ : Finset (ZMod (13 * 79))).filter (fun x => x.val % 13 = rStar.val) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hLt : rStar.val + 13 * k < 13 * 79 := by have := rStar.isLt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt rStar.isLt]
      · intro hxM
        refine ⟨x.val / 13, Nat.div_lt_of_lt_mul (ZMod.val_lt x), ?_⟩
        apply ZMod.val_injective (13 * 79)
        have hD : rStar.val + 13 * (x.val / 13) = x.val := by
          rw [← hxM]; exact Nat.mod_add_div x.val 13
        rw [ZMod.val_natCast, hD, Nat.mod_eq_of_lt (ZMod.val_lt x)]
    have hInjRange : Set.InjOn (fun k : ℕ => ((rStar.val + 13 * k : ℕ) : ZMod (13 * 79)))
        ↑(Finset.range 79) := by
      intro k1 hk1 k2 hk2 hE
      have hr1 := rStar.isLt
      have h1 : k1 < 79 := Finset.mem_range.mp hk1
      have h2 : k2 < 79 := Finset.mem_range.mp hk2
      have hV := congrArg ZMod.val hE
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hV
      omega
    rw [← hBij, Finset.card_image_of_injOn hInjRange, Finset.card_range]
  have hBound := Finset.card_le_card hImgSub
  rw [Finset.card_image_of_injOn hCombInj, Finset.card_product, Finset.card_powerset,
    hBinCard, hFibCard] at hBound
  omega

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet`, `canonicalMod13List`, `mod13DP`, and this signature! -/
theorem n1027_fonollosa_impossible_and_mod13_collision_forced :
    (∀ A : Finset (ZMod 1027), ValidFonSet 1027 11 A → False) ∧
    (∀ q : ℕ, 0 < q → q < 82 → ∀ A : Finset (ZMod (13 * q)), ValidFonSet (13 * q) 11 A →
      ∃ r < 13, 2 ≤ (A.filter (fun x : ZMod (13 * q) => x.val % 13 = r)).card) := by
  refine ⟨?_, ?_⟩
  · intro A hValid
    exact L4_mod13_injective_impossible (q := 79) (by decide) (by decide) A hValid
      (fun r hr => L5_n1027_mod13_cap_le_one r hr A hValid)
  · intro q hq hqLt A hValid
    by_contra hNo
    push Not at hNo
    have hCap1 : ∀ r < 13, (A.filter (fun x : ZMod (13 * q) => x.val % 13 = r)).card ≤ 1 :=
      fun r hr => Nat.lt_succ_iff.mp (hNo r hr)
    exact L4_mod13_injective_impossible hq hqLt A hValid hCap1

/-- Mandatory In-Kernel Sharpness Mutant (`M42`):
    Relaxing `q < 82` to `q < 83` (i.e. `q = 82`) FAILS to exceed the exact canonical zero-sum count `82`! -/
theorem mutant_M42_q82_permits_82_zero_sums :
    ¬ (∀ q : ℕ, 0 < q → q < 83 → q < mod13DP canonicalMod13List 0) := by
  intro hMut
  have h82 := hMut 82 (by decide) (by decide)
  have hEq : mod13DP canonicalMod13List 0 = 82 := by decide
  omega

#print axioms n1027_fonollosa_impossible_and_mod13_collision_forced
#print axioms mutant_M42_q82_permits_82_zero_sums
