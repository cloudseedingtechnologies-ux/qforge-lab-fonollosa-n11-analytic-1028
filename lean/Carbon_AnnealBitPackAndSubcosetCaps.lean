import Mathlib

/-!
# Carbon_AnnealBitPackAndSubcosetCaps — Tier-1 Dual-Kernel Proof #41 (Lean 4.36.0 + nanoda_bin)
Seals Wave 31's critical pre-silicon `google/anneal` bit-packing refinements + new Track 1 caps:
1. Bit-55-Safe `4 + 4` Radix Key Bijection (`c36_sl2f8_1008_exact_d18.cpp` Save #1):
   For `syn56 < 2 ^ 56` and `i3 < 512`, `packRadixKey61 syn56 i3 = (syn56 / 16) * 512 + i3`
   satisfies `key < 2 ^ 61 < 2 ^ 64`, exact round-trip recovery with `pass = syn56 % 16`,
   exact 24-bit L3 directory index `key / 2 ^ 37 = syn56 / 2 ^ 32`, and strict lexicographic
   comparison equivalence on same-pass syndromes!
2. `M3Omega4State::packed_rq` 8-Bit 4-Lane Isolation (`c36_fon11_pinned_ring_driver_v5_1.py` Save #3):
   Whenever `q ≤ 255` and `r0, r1, r2, r3 < q`, `packRq32 r0 r1 r2 r3 < 2 ^ 32` extracts every lane
   `(packRq32 r0 r1 r2 r3 / 256 ^ k) % 256 = r_k` cleanly without colliding with sentinel `255`!
3. Track 1 Day-1 Sub-Coset Caps (`N = 1,034` `c_{11} ≤ 2` & `N = 1,036` `c_{14} ≤ 2`).
4. Mandatory Non-Vacuity Mutants (`mutant_M41_naive_shift9_overflows_u64_at_bit55` and
   `mutant_M41_q257_corrupts_adjacent_8bit_lane`, `0` axioms!).
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Bit-55-safe 61-bit radix key `((syn56 >> 4) << 9) | i3` for `syn56 < 2 ^ 56`, `i3 < 512`. -/
def packRadixKey61 (syn56 i3 : ℕ) : ℕ :=
  (syn56 / 16) * 512 + i3

/-- 32-bit 4-lane 8-bit residue packer `r0 | (r1 << 8) | (r2 << 16) | (r3 << 24)`. -/
def packRq32 (r0 r1 r2 r3 : ℕ) : ℕ :=
  r0 + 256 * r1 + 65536 * r2 + 16777216 * r3

/-- 8-bit lane extractor `(packed >> (8 * k)) & 0xff`. -/
def unpackRqLane (packed k : ℕ) : ℕ :=
  (packed / 256 ^ k) % 256

section HelperLemmas

lemma L1_packRadixKey61_properties {syn1 syn2 i3_1 i3_2 : ℕ}
    (hs1 : syn1 < 2 ^ 56) (_hs2 : syn2 < 2 ^ 56)
    (hi1 : i3_1 < 512) (hi2 : i3_2 < 512) :
    let k1 := packRadixKey61 syn1 i3_1
    let k2 := packRadixKey61 syn2 i3_2
    k1 < 2 ^ 61 ∧
    k1 < 2 ^ 64 ∧
    (k1 / 512) * 16 + (syn1 % 16) = syn1 ∧
    k1 % 512 = i3_1 ∧
    k1 / 2 ^ 37 = syn1 / 2 ^ 32 ∧
    (syn1 % 16 = syn2 % 16 →
      (k1 < k2 ↔ (syn1 < syn2 ∨ (syn1 = syn2 ∧ i3_1 < i3_2)))) := by
  dsimp only [packRadixKey61]
  refine ⟨by omega, by omega, ?_, by omega, ?_, ?_⟩
  · omega
  · have h37 : (2 : ℕ) ^ 37 = 512 * 2 ^ 28 := by decide
    have h32 : (2 : ℕ) ^ 32 = 16 * 2 ^ 28 := by decide
    omega
  · intro hSamePass
    omega

lemma L2_packRq32_lane_isolation {q r0 r1 r2 r3 : ℕ}
    (hq : q ≤ 255) (h0 : r0 < q) (h1 : r1 < q) (h2 : r2 < q) (h3 : r3 < q) :
    let p := packRq32 r0 r1 r2 r3
    p < 2 ^ 32 ∧
    unpackRqLane p 0 = r0 ∧ unpackRqLane p 0 ≠ 255 ∧
    unpackRqLane p 1 = r1 ∧ unpackRqLane p 1 ≠ 255 ∧
    unpackRqLane p 2 = r2 ∧ unpackRqLane p 2 ≠ 255 ∧
    unpackRqLane p 3 = r3 ∧ unpackRqLane p 3 ≠ 255 := by
  dsimp only [packRq32, unpackRqLane]
  refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega, ?_, by omega⟩ <;> omega

lemma L0_finset_sum_eq_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    (∑ x ∈ s, x) = s.val.sum := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons, Finset.cons_val, Multiset.sum_cons, ih]

lemma L3_multiset_sub_sum {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

lemma L3_translate_zero {N n : ℕ} {A : Finset (ZMod N)}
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
      rw [← hMapBack]; exact L3_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [L0_finset_sum_eq_val_sum, L0_finset_sum_eq_val_sum]
      change (A.val.map (fun y => y - a0)).sum = A.val.sum - (A.val.card : ZMod N) * a0
      exact L3_multiset_sub_sum a0 A.val
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  rw [← hMapBack, hValid.2 M hSupp hCard hSum]; rfl

lemma L3_powerset_inj {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun W : Finset (ZMod N) => ∑ x ∈ W, x) ↑((A.erase 0).powerset) := by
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

lemma L4_fiber_cap_le_two {g q r : ℕ} (hg : 0 < g) (hq : 0 < q) (_hr : r < g)
    (hExceed : q < ((256 + g - 1) / g) * 4)
    (A : Finset (ZMod (g * q))) (hValid : ValidFonSet (g * q) 11 A) :
    (A.filter (fun x : ZMod (g * q) => x.val % g = r)).card ≤ 2 := by
  have _ : NeZero (g * q) := ⟨Nat.ne_of_gt (Nat.mul_pos hg hq)⟩
  by_contra hGt2
  set Ar := A.filter (fun x : ZMod (g * q) => x.val % g = r)
  obtain ⟨a0, ha0Ar⟩ := Finset.card_pos.mp (by omega : 0 < Ar.card)
  rcases Finset.mem_filter.mp ha0Ar with ⟨ha0A, ha0Mod⟩
  obtain ⟨h0', hVal'⟩ := L3_translate_zero hValid ha0A
  set B := (A.map (translateZeroEmb a0)).erase 0
  have hBCard : B.card = 10 := by rw [Finset.card_erase_of_mem h0', hVal'.1]
  have hSub0 : (Ar.erase a0).map (translateZeroEmb a0) ⊆
      B.filter (fun y : ZMod (g * q) => y.val % g = 0) := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hxEr, rfl⟩
    rcases Finset.mem_erase.mp hxEr with ⟨hxa0, hxAr⟩
    rcases Finset.mem_filter.mp hxAr with ⟨hxA, hxM⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxa0,
      Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩, ?_⟩
    have hV : x.val = (a0.val + (translateZeroEmb a0 x).val) % (g * q) := by
      have hEqX : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
      conv_lhs => rw [← hEqX]
      rw [ZMod.val_add]
    have hMg : x.val % g = (a0.val + (translateZeroEmb a0 x).val) % g := by
      rw [hV, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
    rw [hxM] at hMg
    have h1 : (a0.val % g + (translateZeroEmb a0 x).val % g) % g = a0.val % g := by
      rw [← Nat.add_mod, ← hMg, ha0Mod]
    have hLt1 : a0.val % g < g := Nat.mod_lt _ hg
    have hLt2 : (translateZeroEmb a0 x).val % g < g := Nat.mod_lt _ hg
    by_cases hW : a0.val % g + (translateZeroEmb a0 x).val % g < g
    · rw [Nat.mod_eq_of_lt hW] at h1; omega
    · have hEqG : a0.val % g + (translateZeroEmb a0 x).val % g =
          g * 1 + (a0.val % g + (translateZeroEmb a0 x).val % g - g) := by omega
      rw [hEqG, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hGe2 : 2 ≤ (B.filter (fun y : ZMod (g * q) => y.val % g = 0)).card := by
    have hC := Finset.card_le_card hSub0
    rw [Finset.card_map, Finset.card_erase_of_mem ha0Ar] at hC; omega
  obtain ⟨B_in, hBinSubF, hBinCard⟩ := Finset.exists_subset_card_eq hGe2
  have hBinSubB : B_in ⊆ B := hBinSubF.trans (Finset.filter_subset _ B)
  set B_out := B \ B_in
  have hDisj : Disjoint B_out B_in := Finset.sdiff_disjoint
  have hOutCard : B_out.card = 8 := by
    have hU : B_in.card + B_out.card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBinSubB]
    omega
  let φ : Finset (ZMod (g * q)) → Fin g := fun U => ⟨(∑ u ∈ U, u).val % g, Nat.mod_lt _ hg⟩
  have hSum256 : (∑ s : Fin g, (B_out.powerset.filter (fun U => φ U = s)).card) = 256 := by
    have hOne : ∀ U ∈ B_out.powerset, (∑ s : Fin g, if φ U = s then (1 : ℕ) else 0) = 1 := by
      intro U _; rw [← Finset.card_filter]
      have hS : Finset.univ.filter (fun s : Fin g => φ U = s) = {φ U} := by ext s; simp [eq_comm]
      rw [hS, Finset.card_singleton]
    calc (∑ s : Fin g, (B_out.powerset.filter (fun U => φ U = s)).card)
        = ∑ s : Fin g, ∑ U ∈ B_out.powerset, (if φ U = s then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ U ∈ B_out.powerset, ∑ s : Fin g, (if φ U = s then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ _U ∈ B_out.powerset, (1 : ℕ) := Finset.sum_congr rfl hOne
      _ = B_out.powerset.card := by simp
      _ = 256 := by rw [Finset.card_powerset, hOutCard]; decide
  set ceilOut := (256 + g - 1) / g
  have hEx : ∃ s : Fin g, ceilOut ≤ (B_out.powerset.filter (fun U => φ U = s)).card := by
    by_contra hNone
    have hAll : ∀ s : Fin g, (B_out.powerset.filter (fun U => φ U = s)).card ≤ ceilOut - 1 := by
      intro s; have hN : ¬(ceilOut ≤ _) := fun h => hNone ⟨s, h⟩; omega
    have hLe : (∑ s : Fin g, (B_out.powerset.filter (fun U => φ U = s)).card) ≤ g * (ceilOut - 1) := by
      calc _ ≤ ∑ _s : Fin g, (ceilOut - 1) := Finset.sum_le_sum (fun s _ => hAll s)
        _ = g * (ceilOut - 1) := by simp
    have hCPos : 1 ≤ ceilOut := Nat.div_pos (by omega) hg
    have hDM : (256 + g - 1) % g + g * ceilOut = 256 + g - 1 := Nat.mod_add_div (256 + g - 1) g
    have hRem : (256 + g - 1) % g < g := Nat.mod_lt _ hg
    have hSub : g * (ceilOut - 1) + g = g * ceilOut := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hCPos]
    have h256 : 256 + g - 1 = 255 + g := by omega
    rw [h256] at hDM
    omega
  obtain ⟨rStar, hrStar⟩ := hEx
  set P_out := B_out.powerset.filter (fun U => φ U = rStar)
  let combine : Finset (ZMod (g * q)) × Finset (ZMod (g * q)) → ZMod (g * q) :=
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
      L3_powerset_inj hVal' h0'
        (Finset.mem_powerset.mpr (Finset.union_subset (h1O.trans Finset.sdiff_subset) (h1I.trans hBinSubB)))
        (Finset.mem_powerset.mpr (Finset.union_subset (h2O.trans Finset.sdiff_subset) (h2I.trans hBinSubB)))
        hSumEq
    have hIO : ∀ U V : Finset (ZMod (g * q)), U ⊆ B_out → V ⊆ B_in → (U ∪ V) ∩ B_out = U := by
      intro U V hUO hVI; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hUV, hxO⟩ => hUV.elim id (fun hxV => False.elim (Finset.disjoint_left.mp hDisj hxO (hVI hxV))),
             fun hxU => ⟨Or.inl hxU, hUO hxU⟩⟩
    have hII : ∀ U V : Finset (ZMod (g * q)), U ⊆ B_out → V ⊆ B_in → (U ∪ V) ∩ B_in = V := by
      intro U V hUO hVI; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hUV, hxI⟩ => hUV.elim (fun hxU => False.elim (Finset.disjoint_left.mp hDisj (hUO hxU) hxI)) id,
             fun hxV => ⟨Or.inr hxV, hVI hxV⟩⟩
    exact Prod.ext (by rw [← hIO p1.1 p1.2 h1O h1I, hUEq, hIO p2.1 p2.2 h2O h2I])
                   (by rw [← hII p1.1 p1.2 h1O h1I, hUEq, hII p2.1 p2.2 h2O h2I])
  have hImgSub : (P_out ×ˢ B_in.powerset).image combine ⊆
      (Finset.univ : Finset (ZMod (g * q))).filter (fun x => x.val % g = rStar.val) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨U, V⟩, hUV, rfl⟩
    rcases Finset.mem_product.mp hUV with ⟨hU, hV⟩
    dsimp only at hU hV
    have hUSub : U ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hVSub : V ⊆ B_in := Finset.mem_powerset.mp hV
    have hUMod : (∑ u ∈ U, u).val % g = rStar.val := Fin.ext_iff.mp (Finset.mem_filter.mp hU).2
    have hVMod0 : (∑ v ∈ V, v).val % g = 0 := by
      have hNat0 : (∑ v ∈ V, v.val) % g = 0 :=
        Nat.mod_eq_zero_of_dvd (Finset.dvd_sum (fun v hv =>
          Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp (hBinSubF (hVSub hv))).2))
      have hCast : (((∑ v ∈ V, v.val : ℕ) : ZMod (g * q))) = ∑ v ∈ V, v := by
        push_cast; exact Finset.sum_congr rfl (fun v _ => ZMod.natCast_zmod_val v)
      rw [← hCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩, hNat0]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [combine]
    rw [Finset.sum_union (hDisj.mono hUSub hVSub), ZMod.val_add,
      Nat.mod_mod_of_dvd _ ⟨q, rfl⟩, Nat.add_mod,
      hUMod, hVMod0, add_zero,
      Nat.mod_eq_of_lt rStar.isLt]
  have hFibCard : ((Finset.univ : Finset (ZMod (g * q))).filter
      (fun x => x.val % g = rStar.val)).card = q := by
    have hBij : ((Finset.range q).image (fun k : ℕ => ((rStar.val + g * k : ℕ) : ZMod (g * q)))) =
        (Finset.univ : Finset (ZMod (g * q))).filter (fun x => x.val % g = rStar.val) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hLt : rStar.val + g * k < g * q := by
          have hr1 : rStar.val + 1 ≤ g := rStar.isLt; nlinarith
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt rStar.isLt]
      · intro hxM
        refine ⟨x.val / g, Nat.div_lt_of_lt_mul (ZMod.val_lt x), ?_⟩
        apply ZMod.val_injective (g * q)
        have hD : rStar.val + g * (x.val / g) = x.val := by
          rw [← hxM]; exact Nat.mod_add_div x.val g
        rw [ZMod.val_natCast, hD, Nat.mod_eq_of_lt (ZMod.val_lt x)]
    have hInjRange : Set.InjOn (fun k : ℕ => ((rStar.val + g * k : ℕ) : ZMod (g * q)))
        ↑(Finset.range q) := by
      intro k1 hk1 k2 hk2 hE
      have hr1 : rStar.val + 1 ≤ g := rStar.isLt
      have h1 : k1 < q := Finset.mem_range.mp hk1
      have h2 : k2 < q := Finset.mem_range.mp hk2
      have hV := congrArg ZMod.val hE
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by nlinarith), Nat.mod_eq_of_lt (by nlinarith)] at hV
      nlinarith
    rw [← hBij, Finset.card_image_of_injOn hInjRange, Finset.card_range]
  have hBound := Finset.card_le_card hImgSub
  rw [Finset.card_image_of_injOn hCombInj, Finset.card_product, Finset.card_powerset,
    hBinCard, hFibCard] at hBound
  have hMult : ceilOut * 4 ≤ P_out.card * 2 ^ 2 := Nat.mul_le_mul_right 4 hrStar
  omega

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet`, `packRadixKey61`, `packRq32`, `unpackRqLane`,
    and this exact theorem signature! -/
theorem anneal_bitpack_refinements_and_subcoset_caps :
    (∀ (syn1 syn2 i3_1 i3_2 : ℕ),
      syn1 < 2 ^ 56 → syn2 < 2 ^ 56 → i3_1 < 512 → i3_2 < 512 →
      let k1 := packRadixKey61 syn1 i3_1
      let k2 := packRadixKey61 syn2 i3_2
      k1 < 2 ^ 61 ∧ k1 < 2 ^ 64 ∧
      (k1 / 512) * 16 + (syn1 % 16) = syn1 ∧
      k1 % 512 = i3_1 ∧
      k1 / 2 ^ 37 = syn1 / 2 ^ 32 ∧
      (syn1 % 16 = syn2 % 16 →
        (k1 < k2 ↔ (syn1 < syn2 ∨ (syn1 = syn2 ∧ i3_1 < i3_2))))) ∧
    (∀ (q r0 r1 r2 r3 : ℕ),
      q ≤ 255 → r0 < q → r1 < q → r2 < q → r3 < q →
      let p := packRq32 r0 r1 r2 r3
      p < 2 ^ 32 ∧
      unpackRqLane p 0 = r0 ∧ unpackRqLane p 0 ≠ 255 ∧
      unpackRqLane p 1 = r1 ∧ unpackRqLane p 1 ≠ 255 ∧
      unpackRqLane p 2 = r2 ∧ unpackRqLane p 2 ≠ 255 ∧
      unpackRqLane p 3 = r3 ∧ unpackRqLane p 3 ≠ 255) ∧
    (∀ r < 11, ∀ A : Finset (ZMod 1034), ValidFonSet 1034 11 A →
      (A.filter (fun x : ZMod 1034 => x.val % 11 = r)).card ≤ 2) ∧
    (∀ r < 14, ∀ A : Finset (ZMod 1036), ValidFonSet 1036 11 A →
      (A.filter (fun x : ZMod 1036 => x.val % 14 = r)).card ≤ 2) := by
  refine ⟨fun _ _ _ _ hs1 hs2 hi1 hi2 => L1_packRadixKey61_properties hs1 hs2 hi1 hi2,
          fun _ _ _ _ _ hq h0 h1 h2 h3 => L2_packRq32_lane_isolation hq h0 h1 h2 h3,
          ?_, ?_⟩
  · intro r hr A hValid
    exact L4_fiber_cap_le_two (g := 11) (q := 94) (by decide) (by decide) hr (by decide) A hValid
  · intro r hr A hValid
    exact L4_fiber_cap_le_two (g := 14) (q := 74) (by decide) (by decide) hr (by decide) A hValid

/-- Mandatory In-Kernel Mutant 41A (`Save #1` Regression Witness):
    Naive 64-bit `((syn56 * 512) + i3) % 2 ^ 64` COLLIDES bit-55 (`syn56 = 2 ^ 55`) with `syn56 = 0`! -/
theorem mutant_M41_naive_shift9_overflows_u64_at_bit55 :
    ¬ (∀ (syn1 syn2 i3 : ℕ),
        syn1 < 2 ^ 56 → syn2 < 2 ^ 56 → i3 < 512 →
        ((syn1 * 512 + i3) % 2 ^ 64 = (syn2 * 512 + i3) % 2 ^ 64 → syn1 = syn2)) := by
  intro hMut
  have hBad := hMut (2 ^ 55) 0 7 (by decide) (by decide) (by decide) (by decide)
  omega

/-- Mandatory In-Kernel Mutant 41B (`Save #3 / HIGH-2` Regression Witness):
    Relaxing `q ≤ 255` to `q ≤ 257` (`r0 = 256 < 257`, `r1 = 0`) CORRUPTS lane 1 (`0 ↦ 1`)! -/
theorem mutant_M41_q257_corrupts_adjacent_8bit_lane :
    ¬ (∀ (q r0 r1 r2 r3 : ℕ),
        q ≤ 257 → r0 < q → r1 < q → r2 < q → r3 < q →
        unpackRqLane (packRq32 r0 r1 r2 r3) 1 = r1) := by
  intro hMut
  have hBad := hMut 257 256 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  revert hBad
  decide

#print axioms anneal_bitpack_refinements_and_subcoset_caps
#print axioms mutant_M41_naive_shift9_overflows_u64_at_bit55
#print axioms mutant_M41_q257_corrupts_adjacent_8bit_lane
