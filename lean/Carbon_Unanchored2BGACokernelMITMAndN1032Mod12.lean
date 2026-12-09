import Mathlib

open scoped Matrix

/-!
# Carbon_Unanchored2BGACokernelMITMAndN1032Mod12 — Milestone Tier-1 Proof #40 (Lean 4.36.0 + nanoda)
Milestone 40/40! Machine-certifies TWO flagship Campaign 36 theorems (`0` warnings, `0` sorry):
1. Unanchored 2BGA Cokernel-MITM & Disjoint Info-Set Exact Completeness (`c36_sl2f8_1008_exact_d18.cpp`):
   Over `ZMod 2`, for ANY 2-block parity-check matrix `[M1 | M2]`, left-annihilator `C2` of `M2`
   (`C2 * M2 = 0`), particular solution `p0` (`M2 *ᵥ p0 = M1 *ᵥ e1`), and `m` pairwise-disjoint
   subsets `Iset : Fin m → Finset JR` that are injective/independent on `ker(M2)`
   (`∀ z ∈ ker(M2), (∀ j ∈ Iset r, z j = 0) → z = 0`):
   - **(1a) Cokernel & Coset Decomposition:** `M1 *ᵥ e1 + M2 *ᵥ e2 = 0` implies `C2 *ᵥ (M1 *ᵥ e1) = 0`
     AND `∃ z : JR → ZMod 2, M2 *ᵥ z = 0 ∧ e2 = p0 + z` (and conversely!).
   - **(1b) Disjoint Info-Set `t = w2 / m` Window Completeness:** If `hammingWt e2 ≤ w2` (`0 < m`)
     and `M1 *ᵥ e1 + M2 *ᵥ e2 = 0` with `M2 *ᵥ p0 = M1 *ᵥ e1`, there EXISTS an info-set index
     `r : Fin m` on which `e2` has local support weight `≤ w2 / m`, uniquely determining `z = e2 + p0`
     from its restriction to `Iset r` (`∀ z' ∈ ker(M2), (∀ j ∈ Iset r, (p0 + z') j = e2 j) → p0 + z' = e2`)!
2. Track 1 `N = 1,032` Global Mod-12 Cap (`c_{12}(A, r) ≤ 3` for ALL `r < 12`, beating `#37`'s `≤ 4`!):
   Proves via Fiber-Pigeonhole at `g = 12, q = 86, m = 4` (`11 * 8 = 88 > 86`) that EVERY mod-12
   residue class holds at most `3` elements in any `ValidFonSet 1032 11 A`!
3. Mandatory Sharpness Mutant (`mutant_M40_under_budget_t_misses_valid_kernel_coset`, standard 3 axioms ONLY!).
-/

/-- Exact Hamming weight `|{j | v j ≠ 0}|` over `ZMod 2`. -/
def hammingWt {α : Type*} [Fintype α] (v : α → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun a : α => v a ≠ 0)).card

/-- Restricted Hamming weight `|{j ∈ S | v j ≠ 0}|` of `v` inside subset `S`. -/
def hammingWtOn {α : Type*} (S : Finset α) (v : α → ZMod 2) : ℕ :=
  (S.filter (fun a : α => v a ≠ 0)).card

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

section HelperLemmas

lemma L0_finset_sum_eq_val_sum {α : Type*} [AddCommMonoid α] [DecidableEq α] (S : Finset α) :
    (∑ x ∈ S, x) = S.val.sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_val_of_notMem ha, Multiset.sum_cons, ih]

/-- L1: Over `ZMod 2`, `u + v = 0 ↔ u = v` for vectors `I → ZMod 2`. -/
lemma L1_zmod2_vec_add_eq_zero_iff {I : Type*} (u v : I → ZMod 2) :
    u + v = 0 ↔ u = v := by
  constructor
  · intro h
    ext i
    have hi : u i + v i = 0 := congrFun h i
    have hSelf : v i + v i = 0 := CharTwo.add_self_eq_zero (v i)
    linear_combination hi - hSelf
  · rintro rfl
    ext i
    exact CharTwo.add_self_eq_zero (u i)

/-- L2: Exact 2BGA Cokernel Necessity + Kernel-Coset Parameterization over `ZMod 2`. -/
lemma L2_cokernel_and_coset_iff {I K JL JR : Type*} [Fintype I] [Fintype JL] [Fintype JR]
    (M1 : Matrix I JL (ZMod 2)) (M2 : Matrix I JR (ZMod 2))
    (C2 : Matrix K I (ZMod 2)) (hAnn : C2 * M2 = 0)
    (e1 : JL → ZMod 2) (e2 : JR → ZMod 2) :
    (Matrix.mulVec M1 e1 + Matrix.mulVec M2 e2 = 0 → Matrix.mulVec C2 (Matrix.mulVec M1 e1) = 0) ∧
    ∀ p0 : JR → ZMod 2, Matrix.mulVec M2 p0 = Matrix.mulVec M1 e1 →
      (Matrix.mulVec M1 e1 + Matrix.mulVec M2 e2 = 0 ↔
        ∃ z : JR → ZMod 2, Matrix.mulVec M2 z = 0 ∧ e2 = p0 + z) := by
  constructor
  · intro hSyz
    have hEq : Matrix.mulVec M1 e1 = Matrix.mulVec M2 e2 :=
      (L1_zmod2_vec_add_eq_zero_iff _ _).mp hSyz
    rw [hEq, Matrix.mulVec_mulVec, hAnn, Matrix.zero_mulVec]
  · intro p0 hp0
    constructor
    · intro hSyz
      have hEq : Matrix.mulVec M1 e1 = Matrix.mulVec M2 e2 :=
        (L1_zmod2_vec_add_eq_zero_iff _ _).mp hSyz
      refine ⟨p0 + e2, ?_, ?_⟩
      · rw [Matrix.mulVec_add, hp0, ← hEq]
        exact (L1_zmod2_vec_add_eq_zero_iff _ _).mpr rfl
      · ext j
        rw [Pi.add_apply, Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero (p0 j), zero_add]
    · rintro ⟨z, hz0, rfl⟩
      rw [Matrix.mulVec_add, hp0, hz0, add_zero]
      exact (L1_zmod2_vec_add_eq_zero_iff _ _).mpr rfl

/-- L3: Pigeonhole across `m > 0` pairwise-disjoint info sets guarantees `∃ r, hammingWtOn (I r) e2 ≤ w2 / m`. -/
lemma L3_exists_infoset_wt_le_div {JR : Type*} [Fintype JR] [DecidableEq JR]
    {m : ℕ} (hm : 0 < m) (I : Fin m → Finset JR)
    (hDisj : ∀ r1 r2 : Fin m, r1 ≠ r2 → Disjoint (I r1) (I r2))
    (e2 : JR → ZMod 2) (w2 : ℕ) (hWt : hammingWt e2 ≤ w2) :
    ∃ r : Fin m, hammingWtOn (I r) e2 ≤ w2 / m := by
  by_contra hAllGt
  have hEach : ∀ r : Fin m, w2 / m + 1 ≤ hammingWtOn (I r) e2 := by
    intro r
    have hNot : ¬ (hammingWtOn (I r) e2 ≤ w2 / m) := fun h => hAllGt ⟨r, h⟩
    omega
  have hPairDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      (fun r : Fin m => (I r).filter (fun j : JR => e2 j ≠ 0)) := by
    intro r1 _ r2 _ hne
    exact (hDisj r1 r2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hSumLe : (∑ r : Fin m, hammingWtOn (I r) e2) ≤ hammingWt e2 := by
    unfold hammingWtOn hammingWt
    rw [← Finset.card_biUnion hPairDisj]
    refine Finset.card_le_card (fun j hj => ?_)
    rcases Finset.mem_biUnion.mp hj with ⟨r, _, hjF⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hjF).2⟩
  have hLower : m * (w2 / m + 1) ≤ ∑ r : Fin m, hammingWtOn (I r) e2 := by
    calc m * (w2 / m + 1)
        = ∑ _r : Fin m, (w2 / m + 1) := by simp
      _ ≤ ∑ r : Fin m, hammingWtOn (I r) e2 := Finset.sum_le_sum (fun r _ => hEach r)
  have hDivMod := Nat.div_add_mod w2 m
  have hRemLt : w2 % m < m := Nat.mod_lt w2 hm
  rw [Nat.mul_add, mul_one] at hLower
  omega

/-- L4: Info-set uniqueness — if `Ir` is an information set for `ker(M2)`, ANY `z' ∈ ker(M2)`
    matching `e2` on `Ir` (`∀ j ∈ Ir, (p0 + z') j = e2 j`) satisfies `p0 + z' = e2` globally! -/
lemma L4_infoset_unique_reconstruction {I JR : Type*} [Fintype JR]
    (M2 : Matrix I JR (ZMod 2)) (Ir : Finset JR)
    (hInfo : ∀ z : JR → ZMod 2, Matrix.mulVec M2 z = 0 → (∀ j ∈ Ir, z j = 0) → z = 0)
    (p0 e2 z : JR → ZMod 2) (hz : Matrix.mulVec M2 z = 0) (he2 : e2 = p0 + z)
    (z' : JR → ZMod 2) (hz' : Matrix.mulVec M2 z' = 0)
    (hMatch : ∀ j ∈ Ir, (p0 + z') j = e2 j) :
    p0 + z' = e2 := by
  have hDiffKer : Matrix.mulVec M2 (z' + z) = 0 := by
    rw [Matrix.mulVec_add, hz', hz, add_zero]
  have hDiffZeroOnIr : ∀ j ∈ Ir, (z' + z) j = 0 := by
    intro j hj
    have hMj := hMatch j hj
    rw [he2, Pi.add_apply, Pi.add_apply] at hMj
    have hEq : z' j = z j := add_left_cancel hMj
    rw [Pi.add_apply, hEq]
    exact CharTwo.add_self_eq_zero (z j)
  have hZeroGlobal : z' + z = 0 := hInfo (z' + z) hDiffKer hDiffZeroOnIr
  have hzEq : z' = z := (L1_zmod2_vec_add_eq_zero_iff z' z).mp hZeroGlobal
  rw [hzEq, he2]

/-- L5: Compact self-contained Fiber-Pigeonhole for `N = 1,032 = 12 * 86` (`c_{12}(A, r) ≤ 3`). -/
lemma L5_multiset_sub_sum {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

lemma L5_translate_zero {N n : ℕ} {A : Finset (ZMod N)}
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
      rw [← hMapBack]; exact L5_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [L0_finset_sum_eq_val_sum, L0_finset_sum_eq_val_sum]
      change (A.val.map (fun y => y - a0)).sum = A.val.sum - (A.val.card : ZMod N) * a0
      exact L5_multiset_sub_sum a0 A.val
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  rw [← hMapBack, hValid.2 M hSupp hCard hSum]; rfl

lemma L5_powerset_inj {N n : ℕ} {A : Finset (ZMod N)}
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
      rw [L0_finset_sum_eq_val_sum, hValA, Multiset.sum_add]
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

lemma L5_n1032_mod12_cap_le_three (r : ℕ) (_hr : r < 12)
    (A : Finset (ZMod 1032)) (hValid : ValidFonSet 1032 11 A) :
    (A.filter (fun x : ZMod 1032 => x.val % 12 = r)).card ≤ 3 := by
  by_contra hGt3
  set Ar := A.filter (fun x : ZMod 1032 => x.val % 12 = r)
  obtain ⟨a0, ha0Ar⟩ := Finset.card_pos.mp (by omega : 0 < Ar.card)
  rcases Finset.mem_filter.mp ha0Ar with ⟨ha0A, ha0Mod⟩
  obtain ⟨h0', hVal'⟩ := L5_translate_zero hValid ha0A
  set B := (A.map (translateZeroEmb a0)).erase 0
  have hBCard : B.card = 10 := by rw [Finset.card_erase_of_mem h0', hVal'.1]
  have hSub0 : (Ar.erase a0).map (translateZeroEmb a0) ⊆
      B.filter (fun y : ZMod 1032 => y.val % 12 = 0) := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hxEr, rfl⟩
    rcases Finset.mem_erase.mp hxEr with ⟨hxa0, hxAr⟩
    rcases Finset.mem_filter.mp hxAr with ⟨hxA, hxM⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxa0,
      Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩, ?_⟩
    have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
    have hV : x.val = (a0.val + (translateZeroEmb a0 x).val) % 1032 := by
      have hEq := congrArg ZMod.val hAdd.symm
      rwa [ZMod.val_add] at hEq
    have hM12 : x.val % 12 = (a0.val + (translateZeroEmb a0 x).val) % 12 := by
      rw [hV, Nat.mod_mod_of_dvd _ ⟨86, by decide⟩]
    have hLt : (translateZeroEmb a0 x).val % 12 < 12 := Nat.mod_lt _ (by decide)
    rw [Nat.add_mod, ha0Mod] at hM12; omega
  have hGe3 : 3 ≤ (B.filter (fun y : ZMod 1032 => y.val % 12 = 0)).card := by
    have hC := Finset.card_le_card hSub0
    rw [Finset.card_map, Finset.card_erase_of_mem ha0Ar] at hC; omega
  obtain ⟨B_in, hBinSubF, hBinCard⟩ := Finset.exists_subset_card_eq hGe3
  have hBinSubB : B_in ⊆ B := hBinSubF.trans (Finset.filter_subset _ B)
  set B_out := B \ B_in
  have hDisj : Disjoint B_out B_in := Finset.disjoint_sdiff.symm
  have hOutCard : B_out.card = 7 := by
    have hU : B_in.card + B_out.card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBinSubB]
    omega
  let φ : Finset (ZMod 1032) → Fin 12 := fun U => ⟨(∑ u ∈ U, u).val % 12, Nat.mod_lt _ (by decide)⟩
  have hSum128 : (∑ s : Fin 12, (B_out.powerset.filter (fun U => φ U = s)).card) = 128 := by
    have hOne : ∀ U ∈ B_out.powerset, (∑ s : Fin 12, if φ U = s then (1 : ℕ) else 0) = 1 := by
      intro U _; rw [← Finset.card_filter]
      have hS : Finset.univ.filter (fun s : Fin 12 => φ U = s) = {φ U} := by ext s; simp [eq_comm]
      rw [hS, Finset.card_singleton]
    calc (∑ s : Fin 12, (B_out.powerset.filter (fun U => φ U = s)).card)
        = ∑ s : Fin 12, ∑ U ∈ B_out.powerset, (if φ U = s then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ U ∈ B_out.powerset, ∑ s : Fin 12, (if φ U = s then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ _U ∈ B_out.powerset, (1 : ℕ) := Finset.sum_congr rfl hOne
      _ = B_out.powerset.card := by simp
      _ = 128 := by rw [Finset.card_powerset, hOutCard]; decide
  have hEx11 : ∃ s : Fin 12, 11 ≤ (B_out.powerset.filter (fun U => φ U = s)).card := by
    by_contra hNone
    have hLe10 : ∀ s : Fin 12, (B_out.powerset.filter (fun U => φ U = s)).card ≤ 10 := by
      intro s; have hN : ¬(11 ≤ _) := fun h => hNone ⟨s, h⟩; omega
    have hTot : (∑ s : Fin 12, (B_out.powerset.filter (fun U => φ U = s)).card) ≤ 120 := by
      calc _ ≤ ∑ _s : Fin 12, 10 := Finset.sum_le_sum (fun s _ => hLe10 s)
        _ = 120 := by decide
    omega
  obtain ⟨rStar, hrStar11⟩ := hEx11
  set P_out := B_out.powerset.filter (fun U => φ U = rStar)
  let combine : Finset (ZMod 1032) × Finset (ZMod 1032) → ZMod 1032 := fun p => ∑ x ∈ (p.1 ∪ p.2), x
  have hCombInj : Set.InjOn combine ((P_out ×ˢ B_in.powerset : Finset _) : Set _) := by
    intro p1 hp1 p2 hp2 hSumEq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp1) with ⟨hp1O, hp1I⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp2) with ⟨hp2O, hp2I⟩
    have h1O : p1.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1O).1
    have h2O : p2.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2O).1
    have h1I : p1.2 ⊆ B_in := Finset.mem_powerset.mp hp1I
    have h2I : p2.2 ⊆ B_in := Finset.mem_powerset.mp hp2I
    have hUEq : p1.1 ∪ p1.2 = p2.1 ∪ p2.2 :=
      L5_powerset_inj hVal' h0'
        (Finset.mem_powerset.mpr (Finset.union_subset (h1O.trans Finset.sdiff_subset) (h1I.trans hBinSubB)))
        (Finset.mem_powerset.mpr (Finset.union_subset (h2O.trans Finset.sdiff_subset) (h2I.trans hBinSubB)))
        hSumEq
    have hIO : ∀ U V : Finset (ZMod 1032), U ⊆ B_out → V ⊆ B_in → (U ∪ V) ∩ B_out = U := by
      intro U V hUO hVI; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hUV, hxO⟩ => hUV.elim id (fun hxV => False.elim (Finset.disjoint_left.mp hDisj hxO (hVI hxV))),
             fun hxU => ⟨Or.inl hxU, hUO hxU⟩⟩
    have hII : ∀ U V : Finset (ZMod 1032), U ⊆ B_out → V ⊆ B_in → (U ∪ V) ∩ B_in = V := by
      intro U V hUO hVI; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hUV, hxI⟩ => hUV.elim (fun hxU => False.elim (Finset.disjoint_left.mp hDisj (hUO hxU) hxI)) id,
             fun hxV => ⟨Or.inr hxV, hVI hxV⟩⟩
    exact Prod.ext (by rw [← hIO p1.1 p1.2 h1O h1I, hUEq, hIO p2.1 p2.2 h2O h2I])
                   (by rw [← hII p1.1 p1.2 h1O h1I, hUEq, hII p2.1 p2.2 h2O h2I])
  have hImgSub : (P_out ×ˢ B_in.powerset).image combine ⊆
      (Finset.univ : Finset (ZMod 1032)).filter (fun x => x.val % 12 = rStar.val) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨U, V⟩, hUV, rfl⟩
    rcases Finset.mem_product.mp hUV with ⟨hU, hV⟩
    have hUSub : U ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hVSub : V ⊆ B_in := Finset.mem_powerset.mp hV
    have hUMod : (∑ u ∈ U, u).val % 12 = rStar.val := Fin.ext_iff.mp (Finset.mem_filter.mp hU).2
    have hVMod0 : (∑ v ∈ V, v).val % 12 = 0 := by
      have hNat0 : (∑ v ∈ V, v.val) % 12 = 0 :=
        Nat.mod_eq_zero_of_dvd (Finset.dvd_sum (fun v hv =>
          Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp (hBinSubF (hVSub hv))).2))
      have hCast : (((∑ v ∈ V, v.val : ℕ) : ZMod 1032)) = ∑ v ∈ V, v := by
        push_cast; exact Finset.sum_congr rfl (fun v _ => ZMod.natCast_zmod_val v)
      rw [← hCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨86, by decide⟩, hNat0]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [combine]
    rw [Finset.sum_union (hDisj.mono hUSub hVSub), ZMod.val_add,
      Nat.mod_mod_of_dvd _ ⟨86, by decide⟩, Nat.add_mod,
      hUMod, hVMod0, add_zero, Nat.mod_eq_of_lt rStar.isLt]
  have hFiber86 : ((Finset.univ : Finset (ZMod 1032)).filter
      (fun x => x.val % 12 = rStar.val)).card = 86 := by
    have hBij : ((Finset.range 86).image (fun k : ℕ => ((rStar.val + 12 * k : ℕ) : ZMod 1032))) =
        (Finset.univ : Finset (ZMod 1032)).filter (fun x => x.val % 12 = rStar.val) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hLt : rStar.val + 12 * k < 1032 := by have hr := rStar.isLt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt rStar.isLt]
      · intro hxM
        refine ⟨x.val / 12, by have := ZMod.val_lt x; omega, ?_⟩
        apply ZMod.val_injective 1032
        have hDec : rStar.val + 12 * (x.val / 12) = x.val := by rw [← hxM]; exact Nat.mod_add_div x.val 12
        rw [ZMod.val_natCast, hDec, Nat.mod_eq_of_lt (ZMod.val_lt x)]
    have hInj : Set.InjOn (fun k : ℕ => ((rStar.val + 12 * k : ℕ) : ZMod 1032)) (Finset.range 86 : Set ℕ) := by
      intro k1 hk1 k2 hk2 hEq
      have h1 : k1 < 86 := Finset.mem_range.mp hk1
      have h2 : k2 < 86 := Finset.mem_range.mp hk2
      have hr := rStar.isLt
      have hV := congrArg ZMod.val hEq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hV
      omega
    rw [← hBij, Finset.card_image_of_injOn hInj, Finset.card_range]
  have h88Le86 := Finset.card_le_card hImgSub
  rw [Finset.card_image_of_injOn hCombInj, Finset.card_product, Finset.card_powerset,
    hBinCard, hFiber86] at h88Le86
  have h88 : 11 * 2 ^ 3 ≤ P_out.card * 2 ^ 3 := Nat.mul_le_mul_right _ hrStar11
  omega

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `hammingWt`, `hammingWtOn`, `ValidFonSet`, and this signature! -/
theorem unanchored_2bga_cokernel_mitm_completeness_and_n1032_mod12 :
    (∀ {I K JL JR : Type*} [Fintype I] [Fintype JL] [Fintype JR] [DecidableEq JR]
       {m : ℕ} (_hm : 0 < m)
       (M1 : Matrix I JL (ZMod 2)) (M2 : Matrix I JR (ZMod 2))
       (C2 : Matrix K I (ZMod 2)) (_hAnn : C2 * M2 = 0)
       (Iset : Fin m → Finset JR)
       (_hDisj : ∀ r1 r2 : Fin m, r1 ≠ r2 → Disjoint (Iset r1) (Iset r2))
       (_hInfo : ∀ r : Fin m, ∀ z : JR → ZMod 2,
          Matrix.mulVec M2 z = 0 → (∀ j ∈ Iset r, z j = 0) → z = 0)
       (e1 : JL → ZMod 2) (e2 p0 : JR → ZMod 2) (w2 : ℕ),
      Matrix.mulVec M2 p0 = Matrix.mulVec M1 e1 →
      hammingWt e2 ≤ w2 →
      Matrix.mulVec M1 e1 + Matrix.mulVec M2 e2 = 0 →
      Matrix.mulVec C2 (Matrix.mulVec M1 e1) = 0 ∧
      ∃ r : Fin m,
        hammingWtOn (Iset r) e2 ≤ w2 / m ∧
        (∃ z : JR → ZMod 2, Matrix.mulVec M2 z = 0 ∧ e2 = p0 + z) ∧
        (∀ z' : JR → ZMod 2, Matrix.mulVec M2 z' = 0 →
          (∀ j ∈ Iset r, (p0 + z') j = e2 j) → p0 + z' = e2)) ∧
    (∀ (r : ℕ), r < 12 → ∀ A : Finset (ZMod 1032), ValidFonSet 1032 11 A →
      (A.filter (fun x : ZMod 1032 => x.val % 12 = r)).card ≤ 3) := by
  refine ⟨?_, L5_n1032_mod12_cap_le_three⟩
  intro I K JL JR _ _ _ _ m hm M1 M2 C2 hAnn Iset hDisj hInfo e1 e2 p0 w2 hp0 hWt hSyz
  obtain ⟨hCokImp, hCosetIff⟩ := L2_cokernel_and_coset_iff M1 M2 C2 hAnn e1 e2
  obtain ⟨z, hz0, he2Eq⟩ := (hCosetIff p0 hp0).mp hSyz
  obtain ⟨r, hrWt⟩ := L3_exists_infoset_wt_le_div hm Iset hDisj e2 w2 hWt
  refine ⟨hCokImp hSyz, r, hrWt, ⟨z, hz0, he2Eq⟩, ?_⟩
  intro z' hz' hMatch
  exact L4_infoset_unique_reconstruction M2 (Iset r) (hInfo r) p0 e2 z hz0 he2Eq z' hz' hMatch

/-- Mandatory In-Kernel Sharpness Mutant (`M40`):
    Reducing the per-infoset local search radius from `w2 / m` to `w2 / m - 1` (`0` when `w2 = m = 2`)
    FAILS on the full Part-1 kernel-coset system `M1 = 0, M2 = [1, 1], C2 = 0` (`2` disjoint rank-1 info sets
    `I 0 = {0}, I 1 = {1}`) at `e1 = 0, p0 = 0, e2 = ![1, 1]` (`w2 = 2`):
    all Part-1 hypotheses (`hAnn, hDisj, hInfo, hp0, hWt, hSyz`) hold, yet NO info set has weight `≤ 0`! -/
theorem mutant_M40_under_budget_t_misses_valid_kernel_coset :
    ¬ (∀ (M1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (M2 : Matrix (Fin 1) (Fin 2) (ZMod 2))
         (C2 : Matrix (Fin 1) (Fin 1) (ZMod 2)),
        C2 * M2 = 0 →
        ∀ (Iset : Fin 2 → Finset (Fin 2)),
        (∀ r1 r2 : Fin 2, r1 ≠ r2 → Disjoint (Iset r1) (Iset r2)) →
        (∀ r : Fin 2, ∀ z : Fin 2 → ZMod 2,
          Matrix.mulVec M2 z = 0 → (∀ j ∈ Iset r, z j = 0) → z = 0) →
        ∀ (e1 : Fin 1 → ZMod 2) (e2 p0 : Fin 2 → ZMod 2),
          Matrix.mulVec M2 p0 = Matrix.mulVec M1 e1 →
          hammingWt e2 ≤ 2 →
          Matrix.mulVec M1 e1 + Matrix.mulVec M2 e2 = 0 →
          ∃ r : Fin 2, hammingWtOn (Iset r) e2 ≤ 2 / 2 - 1) := by
  intro hMut
  let M1 : Matrix (Fin 1) (Fin 1) (ZMod 2) := 0
  let M2 : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of (fun _ _ => 1)
  let C2 : Matrix (Fin 1) (Fin 1) (ZMod 2) := 0
  have hAnn : C2 * M2 = 0 := by simp [C2]
  let I2 : Fin 2 → Finset (Fin 2) := fun r => {r}
  have hDisj2 : ∀ r1 r2 : Fin 2, r1 ≠ r2 → Disjoint (I2 r1) (I2 r2) := by decide
  have hInfo2 : ∀ r : Fin 2, ∀ z : Fin 2 → ZMod 2,
      Matrix.mulVec M2 z = 0 → (∀ j ∈ I2 r, z j = 0) → z = 0 := by
    intro r z hz hzr
    have h0 : z 0 + z 1 = 0 := by
      have := congr_fun hz 0
      simpa [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    funext j
    fin_cases r
    · have hr0 : z 0 = 0 := hzr 0 (by decide)
      fin_cases j
      · exact hr0
      · simpa [hr0] using h0
    · have hr1 : z 1 = 0 := hzr 1 (by decide)
      fin_cases j
      · simpa [hr1] using h0
      · exact hr1
  let e1 : Fin 1 → ZMod 2 := 0
  let e2 : Fin 2 → ZMod 2 := fun _ => 1
  let p0 : Fin 2 → ZMod 2 := 0
  have hp0 : Matrix.mulVec M2 p0 = Matrix.mulVec M1 e1 := by simp [M1, e1, p0]
  have hWt2 : hammingWt e2 ≤ 2 := by decide
  have hSyz : Matrix.mulVec M1 e1 + Matrix.mulVec M2 e2 = 0 := by
    funext i
    fin_cases i
    simp [M1, M2, e1, e2, Matrix.mulVec, dotProduct]
    decide
  obtain ⟨r, hr0⟩ := hMut M1 M2 C2 hAnn I2 hDisj2 hInfo2 e1 e2 p0 hp0 hWt2 hSyz
  revert hr0
  fin_cases r <;> decide

#print axioms unanchored_2bga_cokernel_mitm_completeness_and_n1032_mod12
#print axioms mutant_M40_under_budget_t_misses_valid_kernel_coset
