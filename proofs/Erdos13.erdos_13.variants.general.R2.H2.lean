import OMAReductions.R_Erdos13_erdos_13_variants_general_R2

/-!
Ternary divisor avoidance in an interval of length four times the critical size.

The small-period, odd-column, boundary and removal estimates are adapted from
@jenil-bodhani's merged R1.H1.R1.H3.R1.H2.R1.H3 and
R1.H1.R1.H3.R1.H2.R1.H3.R1.H1 proofs of the general variant.
The Kneser implementation includes work by Mantas Bakšys and Yaël Dillies,
from gdahia/ExtendingPollardForTRepresentableSums at 516693eeee.
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0

In the odd column table, a full column at t rules out the column at 3t.
Triple avoidance gives a second family of reflected pairs. At pivots whose
valuation is at most one, the distance from the endpoint to a multiple of
the odd core bounds the rank. Geometrically spaced ranks then force an
element divisible by four with a quantitative lower bound on its frequency.
-/

namespace OMA.R_Erdos13_erdos_13_variants_general_R1
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma pair_of_few_holes (B : Finset ℕ) {L U h s : ℕ}
    (holes : (Icc L U \ B).card ≤ h) (hsL : 2 * (L + h) ≤ s)
    (hsU : s + 2 * h ≤ 2 * U) :
    ∃ x ∈ B, ∃ y ∈ B, x + y = s := by
  classical
  let D := Icc L U \ B
  let J := Icc (s / 2 - h) (s / 2 + h)
  by_contra hn
  have sub : J ⊆ D ∪ D.image (fun y => s - y) := by
    intro x hx
    have hx' := mem_Icc.mp hx
    have hxI : x ∈ Icc L U := mem_Icc.mpr ⟨by omega, by omega⟩
    have hyI : s - x ∈ Icc L U := mem_Icc.mpr ⟨by omega, by omega⟩
    by_cases hb : x ∈ B
    · have hy : s - x ∉ B := fun hy => hn ⟨x, hb, s - x, hy, by omega⟩
      exact mem_union_right _ (mem_image.mpr
        ⟨s - x, mem_sdiff.mpr ⟨hyI, hy⟩, by omega⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hxI, hb⟩)
  have sizeJ : J.card = 2 * h + 1 := by
    dsimp [J]
    rw [Nat.card_Icc]
    omega
  have imageBound : (D.image (fun y => s - y)).card ≤ D.card := card_image_le
  have sizeBound := (card_le_card sub).trans (card_union_le _ _)
  change D.card ≤ h at holes
  omega

end OMA.R_Erdos13_erdos_13_variants_general_R1
section
open Function MulAction
open scoped Pointwise
namespace Finset
variable {ι α : Type*}
section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}
instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)

def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mulStab_subset_div_right (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma coe_mulStab (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mem_mulStab' (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
  simp [mulStab, singleton_one, filter_true_of_mem]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma Nonempty.of_mulStab : s.mulStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma one_mem_mulStab : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma Nonempty.mulStab (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, (one_mem_mulStab.mpr h)⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma mulStab_nonempty : s.mulStab.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStab, Nonempty.mulStab⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma card_mulStab_eq_one : #s.mulStab = 1 ↔ s.mulStab = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
  rw [← ha.2 _ ha.1, singleton_one]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma Nonempty.mulStab_nontrivial (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
  nontrivial_iff_ne_singleton (one_mem_mulStab.mpr h)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma subset_mulStab_mul_left (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma mulStab_mul (s : Finset α) : s.mulStab * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma smul_mulStab (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma mulStab_mul_mulStab (s : Finset α) : s.mulStab * s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const hs.mulStab]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma inter_mulStab_subset_mulStab_union : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]

end Group
variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma subset_mulStab_mul_right (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma mul_mulStab (s : Finset α) : s * s.mulStab = s := by rw [mul_comm]; exact mulStab_mul _

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
    s * (s * t).mulStab * (t * (s * t).mulStab) = s * t := by
  rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • s.mulStab ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStab.subset

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
  rw [mul_comm, mul_subset_right_iff hs]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma mulStab_idem (s : Finset α) : s.mulStab.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.mulStab, coe_mulStab hs]
  simp

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
@[simp]
lemma mulStab_smul (a : α) (s : Finset α) : (a • s).mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' (Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' (Set.image ((↑) : α → α ⧸ stabilizer α (s : Set α)) s) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma disjoint_smul_finset_mulStab_mul_mulStab :
    ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : #t.mulStab ∣ #(s * t.mulStab) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _

abbrev fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
    #s.mulStab ∣ #t.mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(t.mulStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.mulStab * #(s.image ((↑) : α → α ⧸ stabilizer α (t : Set α))) = #(s * t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ (Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    #(s * t) = #(s * t).mulStab * #((s * t).image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α))) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) ↑(s * t)
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp

end Finset
open Function MulAction
open scoped Pointwise
variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}
namespace Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • C.mulStab).Nonempty)
    (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
    (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
    have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mulStab_union (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b • C.mulStab).Nonempty)
    (hab : ¬(a * b) • C.mulStab ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
    (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
      (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStab by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStab) ∩
        (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStab) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact C.mul_mulStab.symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mul_aux1
    (ih : #(s' * (s' * t').mulStab) + #(t' * (s' * t').mulStab) ≤ #(s' * t') + #(s' * t').mulStab)
    (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab)
    (hnotconv :
      #(C ∪ s' * t') + #(C ∪ s' * t').mulStab < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStab))
    (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * C.mulStab) - #((s ∪ t) * (s' * t').mulStab) : ℤ) <
      #C.mulStab - #(s' * (s' * t').mulStab) - #(t' * (s' * t').mulStab) := by
  set H := C.mulStab
  set H' := (s' * t').mulStab
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
    Disjoint s (a • s.mulStab) := by
  suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose has
  exact subset_trans has hst

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStab))
    (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
        #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) =
        #(a • C.mulStab \
            (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
        #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
            #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
          #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
        #(a • C.mulStab \
            ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
              (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs

variable (s t)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem mul_kneser :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
      ≤ #(s * t) + #(s * t).mulStab := by
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | h n ih =>
  subst hn
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).mulStab *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.mul ht).mulStab_nontrivial.2 hstab))
        card_image_le
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStab := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.mulStab) _ convergent_nonempty
  set H := C.mulStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStab) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStab with hH₁
  set H₂ := (s₂ * t₂).mulStab
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (s₁ * t₁).mulStab)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.mulStab : ℤ) - #(t₁ * (s₁ * t₁).mulStab) ≤
        #((s ∪ t) * C.mulStab) - #((s ∪ t) * (s₁ * t₁).mulStab) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (s₁ * t₁).mulStab)]
  have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStab (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 (one_mem_mulStab.mpr hC))
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]

end Finset
namespace Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def addStab (s : Finset G) : Finset G :=
  @mulStab (Multiplicative G) _ _ s

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mem_addStab {s : Finset G} {x : G} (hs : s.Nonempty) :
    x ∈ s.addStab ↔ x +ᵥ s = s :=
  @mem_mulStab (Multiplicative G) _ _ s x hs

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem add_kneser (s t : Finset G) :
    (s + (s + t).addStab).card + (t + (s + t).addStab).card ≤
      (s + t).card + (s + t).addStab.card :=
  @mul_kneser (Multiplicative G) _ _ s t

end Finset
end
section
open scoped Pointwise
namespace Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma coe_addStab {s : Finset G} (hs : s.Nonempty) :
    (s.addStab : Set G) = AddAction.stabilizer G (s : Set G) :=
  @coe_mulStab (Multiplicative G) _ _ s hs

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma zero_mem_addStab {s : Finset G} : (0 : G) ∈ s.addStab ↔ s.Nonempty :=
  @one_mem_mulStab (Multiplicative G) _ _ s

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma add_addStab (s : Finset G) : s + s.addStab = s :=
  @mul_mulStab (Multiplicative G) _ _ s

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma subset_addStab_add_left {s t : Finset G} (ht : t.Nonempty) :
    s.addStab ⊆ (s + t).addStab :=
  @subset_mulStab_mul_left (Multiplicative G) _ _ s t ht

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma card_nsmul_bound {r : ℕ} (hr : 0 < r) (B : Finset G) (hB : B.Nonempty) :
    r * B.card ≤ (r • B).card + (r - 1) * (r • B).addStab.card := by
  have aux (j : ℕ) (hj : j + 1 ≤ r) :
      (j + 1) * B.card ≤ ((j + 1) • B).card + j * (r • B).addStab.card := by
    induction j with
    | zero => simp
    | succ j ih =>
      let T := (j + 1) • B
      let S := (j + 2) • B
      have hT : T.Nonempty := hB.nsmul
      have hS : S.Nonempty := hB.nsmul
      have hS' : T + B = S := (succ_nsmul B (j + 1)).symm
      have zeroS : 0 ∈ S.addStab := zero_mem_addStab.mpr hS
      have hsmall : T.card + B.card ≤ S.card + S.addStab.card := by
        have kn := add_kneser T B
        rw [hS'] at kn
        exact (Nat.add_le_add (card_le_card (subset_add_left T zeroS))
          (card_le_card (subset_add_left B zeroS))).trans kn
      have hnum : j + 2 + (r - (j + 2)) = r := by omega
      have subset : S.addStab ⊆ (r • B).addStab := by
        have hne : ((r - (j + 2)) • B).Nonempty := hB.nsmul
        have h := subset_addStab_add_left (s := S) hne
        simpa only [S, ← add_nsmul, hnum] using h
      have hcard := card_le_card subset
      have ind := ih (by omega)
      change (j + 1) * B.card ≤ T.card + j * (r • B).addStab.card at ind
      change (j + 2) * B.card ≤ S.card + (j + 1) * (r • B).addStab.card
      nlinarith only [hsmall, hcard, ind]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simpa using aux j le_rfl

end Finset
end
section
namespace Erdos13PivotParity
open Finset
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem small_growth {G : Type*} [AddCommGroup G] [DecidableEq G] (O X : Finset G) (δ : ℕ)
    (on : O.Nonempty) (xz : 0∈X) (slack : (O+X).card≤O.card+δ) (many : 2*δ<X.card) :
    let U := O+X
    X⊆U.addStab ∧ U=O+U.addStab ∧ X.card≤U.addStab.card+δ := by
  classical
  let U := O+X
  let H := U.addStab
  let K := AddAction.stabilizer G (U : Set G)
  have un : U.Nonempty := on.add ⟨0,xz⟩
  have hk (x : G) : x∈H ↔ x∈K := by
    change x∈(U.addStab : Set G) ↔ _
    rw [coe_addStab un]
    rfl
  have zero : 0∈H := zero_mem_addStab.mpr un
  have kn := add_kneser O X
  change (O+H).card+(X+H).card≤U.card+H.card at kn
  have oc := card_le_card (subset_add_left O zero)
  have xc := card_le_card (subset_add_left X zero)
  change U.card≤O.card+δ at slack
  have fit : X⊆H := by
    intro x hx
    by_contra no
    let C := H.image (x+·)
    have dis : Disjoint H C := disjoint_left.mpr (by
      intro u hu hc
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
      exact no ((hk x).mpr (by simpa using K.sub_mem ((hk _).mp hu) ((hk _).mp hv))))
    have sub : H∪C⊆X+H := by
      intro z hz
      rcases mem_union.mp hz with v|v
      · exact (by simpa using add_mem_add xz v)
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp v
        exact add_mem_add hx hv
    have cnt := card_le_card sub
    rw [card_union_of_disjoint dis] at cnt
    have same : C.card=H.card := card_image_of_injective _ (add_right_injective x)
    omega
  have oh : O⊆U := subset_add_left O xz
  have eq : U=O+H := Subset.antisymm (add_subset_add_left fit) (by
    have s := add_subset_add_right (t:=H) oh
    simpa only [H,add_addStab] using s)
  exact ⟨fit,eq,show X.card≤H.card+δ by omega⟩

end Erdos13PivotParity
end
section
namespace Erdos13PivotParity
open Finset
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem index_character {q : ℕ} [NeZero q] (U : Finset (ZMod q)) (un : U.Nonempty) :
    ∃ d : ℕ, d*U.addStab.card=q ∧ (∀ n : ℕ, (n : ZMod q)∈U.addStab → d∣n) ∧
      ∀ x y : ℕ, (x : ZMod q)-(y : ZMod q)∈U.addStab → x ≡ y [MOD d] := by
  classical
  let H := AddAction.stabilizer (ZMod q) (U : Set (ZMod q))
  let Q := ZMod q ⧸ H
  let p := QuotientAddGroup.mk' H
  let g : Q := p 1
  let d := addOrderOf g
  have gen (n : ℕ) : p (n : ZMod q)=n • g := by
    change p (n : ZMod q)=n • p 1
    rw [←map_nsmul]
    simp [nsmul_eq_mul]
  have hd : d=Nat.card Q := by
    apply addOrderOf_eq_card_of_forall_mem_zmultiples
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective H x
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨(z.val : ℤ),?_⟩
    rw [natCast_zsmul,←gen,ZMod.natCast_zmod_val]
  have hs : (U.addStab : Set (ZMod q))=(H : Set (ZMod q)) := coe_addStab un
  have hcard : U.addStab.card=Nat.card H := by
    have e : Nat.card (↑U.addStab : Set (ZMod q))=Nat.card (H : Set (ZMod q)) := congrArg (fun s : Set (ZMod q)=>Nat.card s) hs
    have cc : Nat.card {x // x∈U.addStab}=U.addStab.card := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe _
    exact cc.symm.trans e
  refine ⟨d,?_,?_,?_⟩
  · rw [hd,hcard]
    change H.index*Nat.card H=q
    simpa only [Nat.card_eq_fintype_card,ZMod.card] using H.index_mul_card
  · intro n hn
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [←gen]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change (n : ZMod q)∈(H : Set (ZMod q))
    rw [←hs]; exact hn
  · intro x y hh
    apply (nsmul_eq_nsmul_iff_modEq (x:=g)).mp
    rw [←gen,←gen]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change (x : ZMod q)-(y : ZMod q)∈(H : Set (ZMod q))
    rw [←hs]; exact hh

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem one_coset {G : Type*} [AddCommGroup G] [DecidableEq G] (U : Finset G) (un : U.Nonempty)
    (small : U.card<2*U.addStab.card) (x y : G) (hx : x∈U) (hy : y∈U) : x-y∈U.addStab := by
  classical
  let H := U.addStab
  let K := AddAction.stabilizer G (U : Set G)
  have hk (v : G) : v∈H ↔ v∈K := by change v∈(U.addStab : Set G) ↔ _; rw [coe_addStab un]; rfl
  let C (z : G) := H.image (z+·)
  have inc (z) (hz : z∈U) : C z⊆U := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have h := add_mem_add hz hw
    simpa only [H,add_addStab] using h
  have size (z) : (C z).card=H.card := card_image_of_injective _ (add_right_injective z)
  by_contra no
  have dis : Disjoint (C x) (C y) := disjoint_left.mpr (by
    intro z xz yz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp xz
    obtain ⟨v,hv,eq⟩ := mem_image.mp yz
    have diff : x-y=v-u := by rw [sub_eq_sub_iff_add_eq_add]; simpa only [add_comm,add_left_comm,add_assoc] using eq.symm
    exact no ((hk _).mpr (diff ▸ K.sub_mem ((hk _).mp hv) ((hk _).mp hu))))
  have cnt := card_le_card (union_subset (inc _ hx) (inc _ hy))
  rw [card_union_of_disjoint dis,size,size] at cnt
  change U.card<2*H.card at small
  omega

end Erdos13PivotParity
end
section
namespace Erdos13PivotParity
open Finset
open scoped Pointwise
def parity (p : ℕ) : ZMod (6*p) →+* ZMod 2 := ZMod.castHom (by omega : 2∣6*p) _

def oddClasses (p : ℕ) [NeZero (6*p)] : Finset (ZMod (6*p)) := univ.filter (fun x=>parity p x=1)

def oddPart {p : ℕ} (R : Finset (ZMod (6*p))) := R.filter (fun x=>parity p x=1)

def evenPart {p : ℕ} (R : Finset (ZMod (6*p))) := R.filter (fun x=>parity p x=0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem parity_nat (p n : ℕ) : parity p (n : ZMod (6*p))=1 ↔ Odd n := by
  rw [map_natCast,Nat.odd_iff]
  change (n : ZMod 2)=((1 : ℕ) : ZMod 2) ↔ _
  rw [ZMod.natCast_eq_natCast_iff]
  rfl

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem odd_card (p : ℕ) [NeZero (6*p)] : (oddClasses p).card≤3*p := by
  apply (card_le_card_of_injOn (fun x : ZMod (6*p)=>x.val/2) (t:=range (3*p)) ?_ ?_).trans (by simp)
  · intro x _
    have h := x.val_lt
    exact mem_range.mpr (show x.val/2<3*p by omega)
  · intro x hx y hy eq
    have odd (z) (hz : z∈oddClasses p) : Odd z.val := (parity_nat p _).mp (by
      rw [ZMod.natCast_zmod_val]; exact (mem_filter.mp hz).2)
    obtain ⟨k,hk⟩ := odd _ hx
    obtain ⟨j,hj⟩ := odd _ hy
    apply ZMod.val_injective
    change x.val/2=y.val/2 at eq
    omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem rigid {p : ℕ} [NeZero (6*p)] (R : Finset (ZMod (6*p)))
    (pair : ∀ x∈R,-x∉R) (triple : ∀ x∈R,∀ y∈R,-(x+y)∉R)
    (heavy : 6*p<4*(oddPart R).card+(evenPart R).card) :
    ∃ d : ℕ, 4≤d ∧ (∀ n : ℕ,(n : ZMod (6*p))∈evenPart R → d∣n) ∧
      (8≤d ∨ ∃ c : ℕ, ∀ n : ℕ,(n : ZMod (6*p))∈oddPart R → n ≡ c [MOD d]) := by
  classical
  let O := oddPart R
  let E := evenPart R
  let X := insert 0 E
  let U := O+X
  let H := U.addStab
  have odd (x) (hx : x∈O) := (mem_filter.mp hx).2
  have even (x) (hx : x∈X) : parity p x=0 := by
    rcases mem_insert.mp hx with rfl|e
    · exact map_zero _
    · exact (mem_filter.mp e).2
  have on : O.Nonempty := by
    apply card_pos.mp
    change 6*p<4*O.card+E.card at heavy
    have c := E.card_le_univ
    rw [ZMod.card] at c
    omega
  have xz : 0∈X := mem_insert_self _ _
  have us (x) (hx : x∈U) : parity p x=1 := by
    obtain ⟨o,ho,e,he,rfl⟩ := mem_add.mp hx
    rw [map_add,odd _ ho,even _ he,add_zero]
  have dis : Disjoint U (-O) := disjoint_left.mpr (by
    intro z uz nz
    obtain ⟨o,ho,rfl⟩ := mem_neg.mp nz
    obtain ⟨y,hy,e,he,eq⟩ := mem_add.mp uz
    have om := (mem_filter.mp ho).1
    have ym := (mem_filter.mp hy).1
    rcases mem_insert.mp he with rfl|em
    · rw [add_zero] at eq
      exact pair o om (eq ▸ ym)
    · apply triple y ym e (mem_filter.mp em).1
      simpa [eq] using om)
  have cap {S T : Finset (ZMod (6*p))} (ds : Disjoint S (-T))
      (sc : ∀ x∈S,parity p x=1) (tc : ∀ x∈T,parity p x=1) : S.card+T.card≤3*p := by
    have inc : S∪-T⊆oddClasses p := by
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hz with s|t
      · exact sc _ s
      · obtain ⟨x,hx,rfl⟩ := mem_neg.mp t
        rw [map_neg,tc _ hx]; decide
    have le := (card_le_card inc).trans (odd_card p)
    simpa only [card_union_of_disjoint ds,card_neg] using le
  have lim := cap dis us odd
  have ou : O⊆U := subset_add_left O xz
  have oc := card_le_card ou
  let δ := 3*p-2*O.card
  have ed : E.card≤X.card := card_le_card (subset_insert _ _)
  change 6*p<4*O.card+E.card at heavy
  obtain ⟨small,eq,_⟩ := small_growth O X δ on xz (by change U.card≤O.card+δ; dsimp [δ]; omega) (by dsimp [δ]; omega)
  change X⊆H at small
  change U=O+H at eq
  have du : Disjoint U (-U) := disjoint_left.mpr (by
    intro z uz nz
    obtain ⟨y,uy,rfl⟩ := mem_neg.mp nz
    obtain ⟨o,ho,h,hh,oh⟩ := mem_add.mp (show y∈O+H from eq ▸ uy)
    have tr := add_mem_add uz hh
    change -y+h∈U+U.addStab at tr
    rw [add_addStab,←oh,show -(o+h)+h=-o by abel] at tr
    exact disjoint_left.mp dis tr (mem_neg.mpr ⟨o,ho,rfl⟩))
  have total := cap du us us
  have un : U.Nonempty := on.mono ou
  obtain ⟨d,dh,div,cong⟩ := index_character U un
  change d*H.card=6*p at dh
  obtain ⟨o,om⟩ := on
  have hc : H.card≤U.card := by
    have incl : H.image (o+·)⊆U := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact eq ▸ add_mem_add om hv
    simpa only [card_image_of_injective _ (add_right_injective o)] using card_le_card incl
  have hp : 0<H.card := card_pos.mpr ⟨0,zero_mem_addStab.mpr un⟩
  have dl : 4≤d := Nat.le_of_mul_le_mul_right (by omega : 4*H.card≤d*H.card) hp
  refine ⟨d,dl,fun n hn=>div n (small (mem_insert_of_mem hn)),?_⟩
  by_cases large : 8≤d
  · exact Or.inl large
  right
  refine ⟨o.val,fun n hn=>cong n o.val ?_⟩
  rw [ZMod.natCast_zmod_val]
  apply one_coset U un _ _ _ (ou hn) (ou om)
  change U.card<2*H.card
  have t := Nat.mul_lt_mul_of_pos_right (by omega : d<8) hp
  omega

end Erdos13PivotParity
end
section
namespace FullColumns
open Finset
def Free (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ a ∣ ∑ i, b i

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma allocate (n c k : ℕ) (bound : k ≤ n * c) :
    ∃ t : Fin n → ℕ, (∀ i, t i ≤ c) ∧ ∑ i, t i = k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simpa using bound
    exact ⟨fun _ => 0, fun i => i.elim0, by simp [this]⟩
  | succ n ih =>
    obtain ⟨f, hf, hsum⟩ := ih (k - min k c) (by rw [Nat.succ_mul] at bound; omega)
    refine ⟨Fin.cons (min k c) f, Fin.forall_fin_succ.mpr ⟨by simp, by simpa using hf⟩, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum]
    omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma lift_forbidden {A P : Finset ℕ} {a J r : ℕ} (hJ : 0 < J)
    (allLifts : ∀ u ∈ P, ∀ i ∈ Icc 1 J, i * a + u ∈ A) (free : Free r A)
    {u k : ℕ} (hu : u ∈ P) (b : Fin r → ℕ) (hb : ∀ i, b i ∈ P)
    (hlt : ∀ i, u < b i) (lower : r ≤ k) (upper : k ≤ r * J) :
    ∑ i, b i ≠ k * u := by
  intro hsum
  have cap : k - r ≤ r * (J - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  obtain ⟨t, ht, heq⟩ := allocate r (J - 1) (k - r) cap
  let b' (i : Fin r) := (t i + 1) * a + b i
  have hu' : a + u ∈ A := by simpa using allLifts u hu 1 (mem_Icc.mpr ⟨le_rfl, hJ⟩)
  apply free (a + u) hu' b'
  · intro i
    exact allLifts _ (hb i) _ (mem_Icc.mpr ⟨by omega, by have := ht i; omega⟩)
  · intro i
    dsimp [b']
    rw [Nat.succ_mul]
    have := hlt i
    omega
  · refine ⟨k, ?_⟩
    simp only [b', Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one, heq, hsum]
    rw [Nat.sub_add_cancel lower]
    ring

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma free_shell {A P : Finset ℕ} {a J r : ℕ} (hJ : 0 < J)
    (allLifts : ∀ u ∈ P, ∀ i ∈ Icc 1 J, i * a + u ∈ A)
    (free : Free r A) (X : ℕ) : Free r (P.filter fun x => x ≤ X ∧ X < J*x) := by
  intro u hu b hb hlt hdiv
  obtain ⟨huP, huX, hJu⟩ := mem_filter.mp hu
  have hpos : 0 < u := by by_contra! hn; simp [show u = 0 by omega] at hJu
  obtain ⟨k, hk⟩ := hdiv
  have hlow : r*u ≤ ∑ i, b i := by
    simpa using Finset.sum_le_sum (s := (univ : Finset (Fin r)))
      (f := fun _ => u) (g := b) (fun i _ => (hlt i).le)
  have hhigh : ∑ i, b i ≤ r*(J*u) := by
    simpa using Finset.sum_le_sum (s := (univ : Finset (Fin r)))
      (f := b) (g := fun _ => J*u) (fun i _ => (mem_filter.mp (hb i)).2.1.trans hJu.le)
  rw [hk, mul_comm u k] at hlow hhigh
  exact lift_forbidden hJ allLifts free huP b (fun i => (mem_filter.mp (hb i)).1) hlt
    (Nat.le_of_mul_le_mul_right hlow hpos) (Nat.le_of_mul_le_mul_right (by
      rwa [Nat.mul_assoc] : k*u ≤ r*J*u) hpos) (by simpa [Nat.mul_comm] using hk)

def complete (B : Finset ℕ) (a J : ℕ) : Finset ℕ :=
  (B.image (· % a)).filter fun u => ∀ k ∈ Icc 1 J, k * a + u ∈ B

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma card_bound {B : Finset ℕ} {a J : ℕ} (hj : 0 < J)
    (layers : ∀ b ∈ B, b / a ∈ Icc 1 J) :
    B.card ≤ (J-1) * (B.image (· % a)).card + (complete B a J).card := by
  classical
  let R := B.image (· % a)
  let S (u : ℕ) := (Icc 1 J).filter fun i => i*a+u ∈ B
  have hi (u : ℕ) : (B.filter (fun b => b%a=u)).card ≤ (S u).card := by
    apply card_le_card_of_injOn (fun b => b/a)
    · intro x hx
      obtain ⟨hxB, hmod⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      exact ⟨layers x hxB, by simpa [← hmod, Nat.div_add_mod'] using hxB⟩
    · intro x hx y hy he
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      change x/a=y/a at he
      have ex := Nat.div_add_mod x a
      have ey := Nat.div_add_mod y a
      rw [he, hx'] at ex
      rw [hy'] at ey
      omega
  have each (u) (hu : u ∈ R) :
      (B.filter (fun b => b%a=u)).card ≤ (J-1) + (if u ∈ complete B a J then 1 else 0) := by
    have sub : S u ⊆ Icc 1 J := filter_subset _ _
    have sizeI : (Icc 1 J).card = J := by simp
    have hsize := card_le_card sub
    have hfiber := hi u
    split_ifs with full
    · omega
    · have hne : S u ≠ Icc 1 J := by
        intro hEq
        apply full
        apply mem_filter.mpr
        refine ⟨hu, fun k hk => ?_⟩
        rw [← hEq] at hk
        exact (mem_filter.mp hk).2
      have := card_lt_card (ssubset_of_subset_of_ne sub hne)
      omega
  have sum := Finset.sum_le_sum each
  rw [← card_eq_sum_card_image] at sum
  have hsub : complete B a J ⊆ R := filter_subset _ _
  simpa [sum_add_distrib, Nat.mul_comm, inter_eq_right.mpr hsub] using sum

end FullColumns
end
section
namespace Erdos13Variable
open Finset FullColumns
def CertAt {t : ℕ} (A : Finset ℕ) (e : Fin t → ℕ) (k s n : ℕ) (b : Fin s → ℕ) : Prop :=
  (∀ i, b i ∈ A ∧ n < b i) ∧ (∑ i,b i)+(∑ i,e i)=k*n

def Certificates {t : ℕ} (A S : Finset ℕ) (e : Fin t → ℕ) (k s : ℕ) : Prop :=
  ∀ n ∈ S, ∃ b : Fin s → ℕ, CertAt A e k s n b

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem variable_witness_at {r s t k x y z : ℕ} {A : Finset ℕ}
    (hs : s<r) (room : s+t≤r) (e : Fin t → ℕ) (b : Fin s → ℕ)
    (free : Free r A) (hx : x∈A) (hz : z∈A) (xz : x<z) (yx : y<x)
    (offsets : ∀ i,z+e i∈A) (cert : CertAt A e k s y b)
    (order : ∀ i, x<b i) (prop : (r-s)*(z-x)=k*(x-y)) : False := by
  let l := r-s-t
  have slots : s+(t+l)=r := by dsimp [l]; omega
  have times : t+l=r-s := by dsimp [l]; omega
  let tail := Fin.append (fun i : Fin t => z+e i) (fun _ : Fin l => z)
  let f : Fin (s+(t+l)) → ℕ := Fin.append b tail
  have tailmem (i) : tail i∈A := Fin.addCases (fun j => by simpa [tail] using offsets j)
    (fun _ => by simpa [tail] using hz) i
  have tailord (i) : x<tail i := Fin.addCases (fun j => by
    simpa [tail] using (show x<z+e j by omega)) (fun _ => by simpa [tail] using xz) i
  have mem (i) : f i∈A := Fin.addCases (fun j => by simpa [f] using (cert.1 j).1)
    (fun j => by simpa [f] using tailmem j) i
  have high (i) : x<f i := Fin.addCases (fun j => by simpa [f] using order j)
    (fun j => by simpa [f] using tailord j) i
  have gapY := congrArg (fun n : ℕ => k*n) (Nat.sub_add_cancel yx.le)
  have gapZ := congrArg (fun n : ℕ => (r-s)*n) (Nat.sub_add_cancel xz.le)
  have tz := congrArg (fun n : ℕ => n*z) times
  have num : (∑ i,b i)+(t*z+(∑ i,e i)+l*z)=x*(k+(r-s)) := by
    nlinarith only [cert.2,tz,gapY,gapZ,prop]
  have tally : (∑ i,f i)=x*(k+(r-s)) := by
    simpa [f,tail,Fin.sum_univ_add,Finset.sum_add_distrib] using num
  rw [←slots] at free
  exact free x hx f mem high ⟨k+(r-s),tally⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem remove_fixed_offset_at {s t k n c : ℕ} {A : Finset ℕ} {e : Fin t → ℕ}
    {b : Fin (s+1) → ℕ} (hk : 0<k) (cert : CertAt A e k (s+1) n b)
    (i : Fin (s+1)) (fixed : b i=n+c) :
    n+c∈A ∧ CertAt A (Fin.snoc e c) (k-1) s n (fun j => b (i.succAbove j)) := by
  refine ⟨fixed ▸ (cert.1 i).1,fun j => cert.1 _,?_⟩
  have part := Fin.sum_univ_succAbove b i
  have off : (∑ j, Fin.snoc e c j) = (∑ j,e j)+c := by
    simp [Fin.sum_univ_castSucc]
  have coeff := congrArg (fun m : ℕ => m*n) (Nat.sub_add_cancel (show 1≤k by omega))
  rw [off]
  nlinarith only [cert.2,part,fixed,coeff]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem remove_fixed_offset {s t k c : ℕ} {A S : Finset ℕ} {e : Fin t → ℕ}
    (hk : 0<k) (offsets : ∀ n∈S, ∀ i,n+e i∈A)
    (fixed : ∀ n∈S, ∃ b : Fin (s+1) → ℕ, CertAt A e k (s+1) n b ∧ ∃ i,b i=n+c) :
    (∀ n∈S, ∀ i : Fin (t+1), n + (Fin.snoc e c : Fin (t+1) → ℕ) i ∈ A) ∧ Certificates A S (Fin.snoc e c) (k-1) s := by
  constructor
  · intro n hn j
    obtain ⟨b,hb,i,hi⟩ := fixed n hn
    have last := (remove_fixed_offset_at hk hb i hi).1
    exact Fin.lastCases (by simpa using last) (fun i => by simpa using offsets n hn i) j
  · intro n hn
    obtain ⟨b,hb,i,hi⟩ := fixed n hn
    exact ⟨_,(remove_fixed_offset_at hk hb i hi).2⟩

end Erdos13Variable
end
section
namespace Erdos13WeakArity
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem scaled_sum_bound {ι α : Type*} (I : Finset ι) (A : ι → Finset α) {K B : ℕ}
    (bound : ∀ i ∈ I, K * I.card * (A i).card ≤ B) :
    K * (∑ i ∈ I, (A i).card) ≤ B := by
  classical
  by_cases ne : I.Nonempty
  · have summed : (∑ i ∈ I, K * I.card * (A i).card) ≤ ∑ _i ∈ I, B :=
      sum_le_sum bound
    rw [←Finset.mul_sum] at summed
    simp only [sum_const, smul_eq_mul] at summed
    have h : I.card * (K * (∑ i ∈ I, (A i).card)) ≤ I.card * B := by
      simpa only [Nat.mul_left_comm, Nat.mul_assoc] using summed
    exact Nat.le_of_mul_le_mul_left h (card_pos.mpr ne)
  · simp [not_nonempty_iff_eq_empty.mp ne]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem far_close_count {α : Type*} (S far : Finset α) (close : ℕ → Finset α)
    {K L N C Cfar : ℕ}
    (cover : ∀ x ∈ S, x ∈ far ∨ ∃ i ≤ L, x ∈ close i)
    (farBound : 2*K * far.card ≤ N + Cfar)
    (closeBound : ∀ i ≤ L, 2*K*(L+1) * (close i).card ≤ N + C) :
    K * S.card ≤ N + C + Cfar := by
  classical
  let I := range (L+1)
  have sub : S ⊆ far ∪ I.biUnion close := by
    intro x hx
    rcases cover x hx with hf | ⟨i,hi,hc⟩
    · exact mem_union_left _ hf
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),hc⟩)
  have total : S.card ≤ far.card + ∑ i ∈ I, (close i).card :=
    (card_le_card sub).trans (card_union_le .. |>.trans
      (Nat.add_le_add_left (card_biUnion_le ..) _))
  have closeSum : 2*K * (∑ i ∈ I, (close i).card) ≤ N+C :=
    scaled_sum_bound I close (fun i hi => by
      simpa only [I,card_range] using closeBound i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have scaled := Nat.mul_le_mul_left (2*K) total
  rw [Nat.mul_add] at scaled
  have both : 2*(K*S.card) ≤ 2*N + C + Cfar := by
    rw [←Nat.mul_assoc]
    omega
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem finite_union_bound {ι α : Type*} (I : Finset ι) (S : Finset α)
    (A : ι → Finset α) {K B : ℕ}
    (cover : ∀ x ∈ S, ∃ i ∈ I, x ∈ A i)
    (bound : ∀ i ∈ I, K * I.card * (A i).card ≤ B) :
    K * S.card ≤ B := by
  classical
  have sub : S ⊆ I.biUnion A := fun x hx => mem_biUnion.mpr (cover x hx)
  exact (Nat.mul_le_mul_left K ((card_le_card sub).trans (card_biUnion_le ..))).trans
    (scaled_sum_bound I A bound)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem union_over_multipliers (I : Finset ℕ) (S : Finset ℕ) (A : ℕ → Finset ℕ)
    (C : ℕ → ℕ) {K N : ℕ} (cover : ∀ x ∈ S, ∃ k ∈ I, x ∈ A k)
    (bound : ∀ k ∈ I, K * I.card * (A k).card ≤ N + C k) :
    K * S.card ≤ N + ∑ k ∈ I, C k := by
  classical
  apply finite_union_bound I S A cover
  intro k hk
  exact (bound k hk).trans (Nat.add_le_add_left
    (single_le_sum (fun k _ => Nat.zero_le (C k)) hk) _)

end Erdos13WeakArity
end
section
namespace Erdos13Shorter
open Finset FullColumns Erdos13Variable Erdos13WeakArity
open scoped Classical
def HasWitness (A : Finset ℕ) (s n : ℕ) : Prop :=
  ∃ b : Fin s → ℕ, (∀ i,b i∈A) ∧ (∀ i,n<b i) ∧ n ∣ ∑ i,b i

def Multiplier (A : Finset ℕ) (s k n : ℕ) : Prop :=
  ∃ b : Fin s → ℕ, (∀ i,b i∈A ∧ n<b i) ∧ (∑ i,b i)=k*n

def FixedSparse (r : ℕ) : Prop :=
  ∀ s<r, ∀ k, s<k → ∀ D, 0<D → ∃ C : ℕ, ∀ (N : ℕ) (A F : Finset ℕ),
  F ⊆ range N → F ⊆ A → Free r A → (∀ n∈F, Multiplier A s k n) → D*F.card≤N+C

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem shorter_sparse {r : ℕ} (fixed : FixedSparse r) {s : ℕ} (spos : 0<s) (hs : s<r)
    (K : ℕ) (kpos : 0<K) : ∃ C : ℕ, ∀ (N : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 N → Free r A → K*(A.filter (fun n => HasWitness A s n)).card ≤ N+C := by
  classical
  let H := 2*K
  have hp : 0<H := by dsimp [H]; omega
  let I := Ioc s (s*H)
  let D := H*I.card
  have Ine : I.Nonempty := ⟨s*H,mem_Ioc.mpr ⟨by
    have z := Nat.mul_lt_mul_of_pos_left (show 1<H by dsimp [H]; omega) spos
    simpa using z,le_rfl⟩⟩
  have dpos : 0<D := Nat.mul_pos hp (card_pos.mpr Ine)
  let valid (k C : ℕ) : Prop := ∀ (hk : k∈I) (N : ℕ) (A F : Finset ℕ),
      F⊆range N → F⊆A → Free r A → (∀ n∈F, Multiplier A s k n) → D*F.card≤N+C
  have many (k : ℕ) : ∃ C : ℕ, valid k C := by
    by_cases hk : k∈I
    · obtain ⟨C,hC⟩ := fixed s hs k (mem_Ioc.mp hk).1 D dpos
      exact ⟨C,fun _ => hC⟩
    · exact ⟨0,fun h => (hk h).elim⟩
  choose C bound using many
  refine ⟨H+1+∑ k∈I,C k,?_⟩
  intro N A sub free
  let S := A.filter (fun n => HasWitness A s n)
  let small := S.filter (fun n => H*n<N)
  let big := S.filter (fun n => ¬H*n<N)
  have split : small.card+big.card=S.card := card_filter_add_card_filter_not ..
  have little : H*small.card ≤ N+H := by
    have smallsub : small ⊆ range (N/H+1) := by
      intro n hn
      have b := (mem_filter.mp hn).2
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; omega)))
    have cnt := Nat.mul_le_mul_left H (card_le_card smallsub)
    rw [card_range,Nat.mul_add,Nat.mul_one,mul_comm H (N/H)] at cnt
    have := Nat.div_mul_le_self N H
    omega
  let F := fun k => big.filter (fun n => Multiplier A s k n)
  have inside : big⊆A := (filter_subset _ _).trans (filter_subset _ _)
  have cover (n) (hn : n∈big) : ∃ k∈I,n∈F k := by
    have memS := (mem_filter.mp hn).1
    obtain ⟨b,hb,high,k,eq⟩ := (mem_filter.mp memS).2
    have npos := (mem_Icc.mp (sub (inside hn))).1
    have low : s*n < ∑ i,b i := by
      have := sum_lt_sum_of_nonempty (s:= (univ : Finset (Fin s)))
        ⟨⟨0,spos⟩,mem_univ _⟩ (fun i _ => high i)
      simpa using this
    have up : (∑ i,b i) ≤ s*N := by
      have := sum_le_sum (s:=(univ : Finset (Fin s))) (fun i _ => (mem_Icc.mp (sub (hb i))).2)
      simpa using this
    have mulbig : s*N ≤ s*(H*n) := Nat.mul_le_mul_left s (by have := (mem_filter.mp hn).2; omega)
    rw [mul_comm n k] at eq
    have kgt : s<k := Nat.lt_of_mul_lt_mul_right (eq ▸ low)
    have kle : k ≤ s*H := by
      apply Nat.le_of_mul_le_mul_right _ npos
      rw [←eq,Nat.mul_assoc]
      exact up.trans mulbig
    exact ⟨k,mem_Ioc.mpr ⟨kgt,kle⟩,mem_filter.mpr ⟨hn,b,fun i => ⟨hb i,high i⟩,eq⟩⟩
  have bigbound : H*big.card ≤ (N+1)+∑ k∈I,C k := by
    apply union_over_multipliers I big F C cover
    intro k hk
    have subA : F k ⊆ A := (filter_subset _ _).trans inside
    exact bound k hk (N+1) A (F k) (fun n hn => mem_range.mpr
      (Nat.lt_succ_of_le (mem_Icc.mp (sub (subA hn))).2)) subA free (fun n hn => (mem_filter.mp hn).2)
  change K*S.card ≤ _
  have scale := congrArg (fun n : ℕ => H*n) split
  rw [Nat.mul_add] at scale
  dsimp only [H] at little bigbound scale
  dsimp only [H]
  simp only [Nat.mul_assoc] at little bigbound scale
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem simultaneous_removal_of_fixed {r : ℕ} (fixed : FixedSparse r)
    (K : ℕ) (kp : 0<K) : ∃ C : ℕ, ∀ (N : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 N → Free r A → ∃ B ⊆ A, K*(A \ B).card ≤ N+C ∧
      ∀ s : ℕ, 0<s → s≤r → Free s B := by
  classical
  let I := Ico 1 r
  let D := K*(I.card+1)
  have dp : 0<D := Nat.mul_pos kp (by omega)
  let valid (s C : ℕ) : Prop := ∀ (hs : s∈I) (N : ℕ) (A : Finset ℕ),
      A ⊆ Icc 1 N → Free r A → D*(A.filter (fun n => HasWitness A s n)).card ≤ N+C
  have per (s : ℕ) : ∃ C : ℕ, valid s C := by
    by_cases h : s∈I
    · obtain ⟨C,hit⟩ := shorter_sparse fixed (mem_Ico.mp h).1 (mem_Ico.mp h).2 D dp
      exact ⟨C,fun _ => hit⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose C bound using per
  refine ⟨∑ s∈I,C s,?_⟩
  intro N A sub free
  let B := A.filter (fun n => ∀ s∈I, ¬HasWitness A s n)
  have inc : B ⊆ A := filter_subset _ _
  refine ⟨B,inc,?_,?_⟩
  · let F := fun s => A.filter (fun n => HasWitness A s n)
    apply union_over_multipliers I (A \ B) F C
    · intro n hn
      obtain ⟨a,nb⟩ := mem_sdiff.mp hn
      have failure : ¬∀ s∈I, ¬HasWitness A s n := fun h => nb (mem_filter.mpr ⟨a,h⟩)
      push Not at failure
      obtain ⟨s,hs,mem⟩ := failure
      exact ⟨s,hs,mem_filter.mpr ⟨a,mem⟩⟩
    · intro s hs
      have kk : K*I.card ≤ D := Nat.mul_le_mul_left K (by omega)
      exact (Nat.mul_le_mul_right _ kk).trans (bound s hs N A sub free)
  · intro s sp sr a ha b hb hlt div
    by_cases eq : s=r
    · subst s
      exact free a (inc ha) b (fun i => inc (hb i)) hlt div
    · exact (mem_filter.mp ha).2 s (mem_Ico.mpr ⟨sp,by omega⟩)
        ⟨b,fun i => inc (hb i),hlt,div⟩

end Erdos13Shorter
end
section
namespace Erdos13Mirrored
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma carries_shape {u v M h i j d : ℕ}
    (small : i+d < M) (_small' : j+d < M)
    {c lo hi : ℕ}
    (center : h = c+u*(M-i)+v*j)
    (east : h = hi+u*(M-(i+d))+v*j)
    (north : h = lo+u*(M-i)+v*(j+d)) :
    lo+v*d=c ∧ c+u*d=hi := by
  have cut : M-(i+d)+d=M-i := by omega
  have sc := congrArg (u*·) cut
  rw [Nat.mul_add] at sc north
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma carries_shape_rev {u v M k i j d : ℕ}
    (_small : i+d < M) (small' : j+d < M)
    {c lo hi : ℕ}
    (center : k = c+u*(i+d)+v*(M-(j+d)))
    (west : k = hi+u*i+v*(M-(j+d)))
    (south : k = lo+u*(i+d)+v*(M-j)) :
    lo+v*d=c ∧ c+u*d=hi := by
  have cut : M-(j+d)+d=M-j := by omega
  have sc := congrArg (v*·) cut
  rw [Nat.mul_add] at sc center south
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pattern_of_corner {S : Finset ℕ} {T : Finset (ℕ × ℕ)} {u v M h k : ℕ}
    (box : T ⊆ range M ×ˢ range M)
    (maps : ∀ ij∈T, (∃ x∈S, h=x+u*(M-ij.1)+v*ij.2) ∧
                     (∃ y∈S, k=y+u*ij.1+v*(M-ij.2)))
    (existsCorner : ¬ IsCornerFree (T : Set (ℕ × ℕ))) :
    ∃ y∈S, ∃ x∈S, ∃ z∈S, ∃ d, 0<d ∧ d<M ∧ y+v*d=x ∧ x+u*d=z := by
  classical
  unfold IsCornerFree at existsCorner
  push Not at existsCorner
  obtain ⟨i,j,i',j',cor,ne⟩ := existsCorner
  obtain ⟨aa,ab,ba,spacing⟩ := cor
  have limits (p : ℕ × ℕ) (hp : p∈T) : p.1<M ∧ p.2<M := by
    simpa only [mem_product,mem_range] using box hp
  have l1 := limits _ aa
  have l2 := limits _ ab
  have l3 := limits _ ba
  change i<M ∧ j<M at l1
  change i<M ∧ j'<M at l2
  change i'<M ∧ j<M at l3
  rcases lt_or_gt_of_ne ne with forward | back
  · let d := i'-i
    have ii : i'=i+d := by dsimp [d]; omega
    have jj : j'=j+d := by dsimp [d]; omega
    obtain ⟨c,hc,C⟩ := (maps _ aa).1
    obtain ⟨hi,hhi,H⟩ := (maps _ ba).1
    obtain ⟨lo,hlo,L⟩ := (maps _ ab).1
    refine ⟨lo,hlo,c,hc,hi,hhi,d,by dsimp [d]; omega,by dsimp [d]; omega,?_⟩
    exact carries_shape (u:=u) (v:=v) (h:=h) (by omega : i+d<M) (by omega : j+d<M)
      C (by simpa only [←ii] using H) (by simpa only [←jj] using L)
  · let d := i-i'
    have ii : i=i'+d := by dsimp [d]; omega
    have jj : j=j'+d := by dsimp [d]; omega
    obtain ⟨c,hc,C⟩ := (maps _ aa).2
    obtain ⟨hi,hhi,H⟩ := (maps _ ba).2
    obtain ⟨lo,hlo,L⟩ := (maps _ ab).2
    refine ⟨lo,hlo,c,hc,hi,hhi,d,by dsimp [d]; omega,by dsimp [d]; omega,?_⟩
    exact carries_shape_rev (u:=u) (v:=v) (k:=k) (by omega : i'+d<M) (by omega : j'+d<M)
      (by simpa only [←ii,←jj] using C) (by simpa only [←jj] using H)
      (by simpa only [←ii] using L)

end Erdos13Mirrored
end
section
namespace Erdos13Mirrored
open Finset
noncomputable def gridSize (K : ℕ) : ℕ :=
  cornersTheoremBound (((1:ℝ)/((K:ℝ)^2))/9)+1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem shape_from_large_fiber {S : Finset ℕ} {T : Finset (ℕ × ℕ)}
    {u v M h k K W : ℕ} (Kpos : 0<K) (Wpos : 0<W)
    (grid : gridSize K ≤ M) (wide : W ≤ K*S.card)
    (big : S.card^2*M^2 ≤ W^2*T.card)
    (box : T ⊆ range M ×ˢ range M)
    (maps : ∀ ij∈T, (∃ x∈S, h=x+u*(M-ij.1)+v*ij.2) ∧
                     (∃ y∈S, k=y+u*ij.1+v*(M-ij.2))) :
    ∃ y∈S, ∃ x∈S, ∃ z∈S, ∃ d, 0<d ∧ d<M ∧ y+v*d=x ∧ x+u*d=z := by
  have power := Nat.pow_le_pow_left wide 2
  have lower : W^2*M^2 ≤ W^2*(K^2*T.card) := calc
    _ ≤ (K*S.card)^2*M^2 := Nat.mul_le_mul_right _ power
    _ = K^2*(S.card^2*M^2) := by ring
    _ ≤ K^2*(W^2*T.card) := Nat.mul_le_mul_left _ big
    _ = _ := by ring
  have card : M^2 ≤ K^2*T.card := Nat.le_of_mul_le_mul_left lower (by positivity)
  have dens : ((1:ℝ)/(K:ℝ)^2)*M^2 ≤ T.card := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    exact_mod_cast (by simpa only [mul_comm] using card : M^2 ≤ T.card*K^2)
  exact pattern_of_corner box maps
    (corners_theorem_nat (by positivity : 0<(1:ℝ)/(K:ℝ)^2)
      (show cornersTheoremBound (((1:ℝ)/(K:ℝ)^2)/9) ≤ M from (Nat.le_succ _).trans grid) T box dens)

end Erdos13Mirrored
end
section
namespace Erdos13Mirrored
open Finset
noncomputable def fiber (S : Finset ℕ) (u v M h k : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (range M ×ˢ range M).filter fun p =>
    ∃ x ∈ S, ∃ y ∈ S,
      h = x + u * (M-p.1) + v * p.2 ∧ k = y + u * p.1 + v * (M-p.2)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem card_le_sum_fibers {S : Finset ℕ} {N : ℕ} (sub : S ⊆ range N) (u v M : ℕ) :
    S.card^2 * M^2 ≤
      ∑ h ∈ range (N+(u+v)*M+1), ∑ k ∈ range (N+(u+v)*M+1), (fiber S u v M h k).card := by
  classical
  let L := N+(u+v)*M+1
  let keys := range L ×ˢ range L
  let dom := (S ×ˢ S) ×ˢ (range M ×ˢ range M)
  let tgt := keys.sigma fun t => fiber S u v M t.1 t.2
  let f : (ℕ × ℕ) × (ℕ × ℕ) → (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    fun p => ⟨(p.1.1 + u*(M-p.2.1) + v*p.2.2, p.1.2 + u*p.2.1 + v*(M-p.2.2)),p.2⟩
  have bound (x s t : ℕ) (hx : x ∈ S) (hs : s ≤ M) (ht : t ≤ M) :
      x + u*s + v*t < L := by
    have h₁ := Nat.mul_le_mul_left u hs
    have h₂ := Nat.mul_le_mul_left v ht
    have h₃ := mem_range.mp (sub hx)
    dsimp [L]
    rw [Nat.add_mul]
    omega
  have maps p (hp : p ∈ dom) : f p ∈ tgt := by
    obtain ⟨⟨x,y⟩,i,j⟩ := p
    obtain ⟨hxy,hij⟩ := mem_product.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    apply mem_sigma.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩
    · exact bound x _ _ hx (Nat.sub_le ..) (mem_range.mp hj).le
    · exact bound y _ _ hy (mem_range.mp hi).le (Nat.sub_le ..)
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩, x,hx,y,hy,rfl,rfl⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,i,j⟩ ⟨⟨x',y'⟩,i',j'⟩ he
    have hi := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ => z.2.1) he
    have hj := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ => z.2.2) he
    change i=i' at hi
    change j=j' at hj
    subst i'
    subst j'
    have hx := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ => z.1.1) he
    have hy := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ => z.1.2) he
    change x+u*(M-i)+v*j = x'+u*(M-i)+v*j at hx
    change y+u*i+v*(M-j) = y'+u*i+v*(M-j) at hy
    have ex : x=x' := by omega
    have ey : y=y' := by omega
    rw [ex,ey]
  have cnt := card_le_card_of_injOn f maps (fun _ _ _ _ h => inj h)
  simpa only [dom,tgt,keys,L,card_product,card_range,card_sigma,sum_product,pow_two] using cnt

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem exists_large_fiber {S : Finset ℕ} {N : ℕ} (sub : S ⊆ range N) (u v M : ℕ) :
    ∃ h ∈ range (N+(u+v)*M+1), ∃ k ∈ range (N+(u+v)*M+1),
      S.card^2 * M^2 ≤ (N+(u+v)*M+1)^2 * (fiber S u v M h k).card := by
  classical
  let L := N+(u+v)*M+1
  let K := range L ×ˢ range L
  let weight (t : ℕ × ℕ) := (fiber S u v M t.1 t.2).card
  have pos : 0 < L := Nat.succ_pos _
  have ne : K.Nonempty := ⟨(0,0),mem_product.mpr ⟨mem_range.mpr pos,mem_range.mpr pos⟩⟩
  obtain ⟨t,ht,hm⟩ := K.exists_max_image weight ne
  obtain ⟨hh,hk⟩ := mem_product.mp ht
  refine ⟨t.1,hh,t.2,hk,?_⟩
  have total : S.card^2*M^2 ≤ ∑ z ∈ K,weight z := by
    simpa [K,L,weight,sum_product] using card_le_sum_fibers sub u v M
  have maxbound := sum_le_sum (fun z hz => hm z hz)
  exact total.trans (maxbound.trans_eq (by simp [K,L,weight,pow_two]))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem exists_dense_fiber {S : Finset ℕ} {N : ℕ} (sub : S ⊆ range N) (u v M : ℕ) :
    ∃ h k : ℕ, S.card^2 * M^2 ≤ (N+(u+v)*M+1)^2 * (fiber S u v M h k).card := by
  obtain ⟨h,_,k,_,hk⟩ := exists_large_fiber sub u v M
  exact ⟨h,k,hk⟩

end Erdos13Mirrored
end
section
namespace Erdos13Mirrored
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem dense_positive_shape {S : Finset ℕ} {N u v K : ℕ}
    (sub : S ⊆ range N) (Kpos : 0<K)
    (large : N+(u+v)*gridSize K+1 ≤ K*S.card) :
    ∃ y∈S, ∃ x∈S, ∃ z∈S, ∃ d, 0<d ∧ d<gridSize K ∧ y+v*d=x ∧ x+u*d=z := by
  classical
  let M := gridSize K
  obtain ⟨h,k,cap⟩ := exists_dense_fiber sub u v M
  let T := fiber S u v M h k
  have bounds : T ⊆ range M ×ˢ range M := filter_subset _ _
  have maps (ij : ℕ × ℕ) (hij : ij∈T) :
      (∃ x∈S, h=x+u*(M-ij.1)+v*ij.2) ∧ (∃ y∈S, k=y+u*ij.1+v*(M-ij.2)) := by
    obtain ⟨x,hx,y,hy,h1,h2⟩ := (mem_filter.mp hij).2
    exact ⟨⟨x,hx,h1⟩,y,hy,h2⟩
  exact shape_from_large_fiber Kpos (by omega : 0<N+(u+v)*M+1) (by rfl : gridSize K ≤ M)
      large cap bounds maps

end Erdos13Mirrored
end
section
namespace Erdos13Variable
open Finset FullColumns Erdos13Mirrored
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem far_certificates {r s t k K N : ℕ}
    (hs : s<r) (room : s+t≤r) (hk : 0<k) (hK : 0<K) (e : Fin t → ℕ)
    {A S : Finset ℕ} (sub : S ⊆ range N) (inside : S ⊆ A) (free : Free r A)
    (offsets : ∀ n∈S, ∀ i,n+e i∈A)
    (cert : ∀ n ∈ S, ∃ b : Fin s → ℕ, CertAt A e k s n b ∧
      ∀ i,n+(r-s)*gridSize K<b i) :
    K*S.card ≤ N+(k+(r-s))*gridSize K := by
  by_contra! large
  obtain ⟨y,hy,x,hx,z,hz,d,dp,ds,yx,xz⟩ := dense_positive_shape (u:=k) (v:=r-s)
    sub hK (by omega)
  have vg : 0<(r-s)*d := Nat.mul_pos (by omega) dp
  have ug := Nat.mul_pos hk dp
  have first : x-y=(r-s)*d := by omega
  have second : z-x=k*d := by omega
  obtain ⟨b,hb,far⟩ := cert y hy
  apply variable_witness_at hs room e b free (inside hx) (inside hz) (by omega) (by omega)
    (offsets z hz) hb
  · intro i
    have lim := Nat.mul_le_mul_left (r-s) ds.le
    have f := far i
    omega
  · rw [first,second]
    ring

end Erdos13Variable
end
section
namespace Erdos13WeakArity
open Finset FullColumns Erdos13Variable Erdos13Mirrored
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma weak_arity_density_uniform (r s k K : ℕ) (hs : s<r) (hk : s<k) (KP : 0<K) :
    ∃ C : ℕ, ∀ (t : ℕ), s+t≤r → ∀ (e : Fin t → ℕ) (N : ℕ) (A S : Finset ℕ),
      S ⊆ range N → S ⊆ A → Free r A → (∀ n∈S, ∀ i, n+e i∈A) →
      Certificates A S e k s → K*S.card ≤ N+C := by
  classical
  induction s generalizing k K with
  | zero =>
    refine ⟨K,?_⟩
    intro t room e N A S sub inc free off cert
    have card : S.card≤1 := by
      apply card_le_one.mpr
      intro n hn m hm
      obtain ⟨b,eq₁⟩ := cert n hn
      obtain ⟨c,eq₂⟩ := cert m hm
      have e₁ : (∑ i,e i)=k*n := by simpa using eq₁.2
      have e₂ : (∑ i,e i)=k*m := by simpa using eq₂.2
      exact Nat.eq_of_mul_eq_mul_left hk (e₁.symm.trans e₂)
    have h := Nat.mul_le_mul_left K card
    omega
  | succ s ih =>
    let v := r-(s+1)
    let G := gridSize (2*K)
    let L := v*G
    let Cfar := (k+v)*G
    have vp : 0<v := by dsimp [v]; omega
    have kp : 0<k := by omega
    have Kbig : 0<2*K*(L+1) := by positivity
    obtain ⟨C,lower⟩ := ih (k:=k-1) (K:=2*K*(L+1)) (by omega) (by omega) Kbig
    refine ⟨C+Cfar,?_⟩
    intro t room e N A S sub inc free off cert
    choose! b hb using cert
    let far := S.filter (fun n => ∀ i, n+L < b n i)
    let close (c : ℕ) := S.filter (fun n => ∃ i, b n i=n+c)
    rw [←Nat.add_assoc]
    apply far_close_count S far close (L:=L)
    · intro n hn
      by_cases h : ∀ i, n+L < b n i
      · exact Or.inl (mem_filter.mpr ⟨hn,h⟩)
      · push Not at h
        obtain ⟨i,small⟩ := h
        have large := ((hb n hn).1 i).2
        exact Or.inr ⟨b n i-n,by omega,mem_filter.mpr ⟨hn,i,by omega⟩⟩
    · have fin : far ⊆ S := filter_subset _ _
      exact far_certificates hs room kp (by omega : 0<2*K) e (fin.trans sub) (fin.trans inc)
        free (fun n hn => off n (fin hn)) (fun n hn => ⟨b n,hb n (fin hn),(mem_filter.mp hn).2⟩)
    · intro c hc
      have cin : close c ⊆ S := filter_subset _ _
      obtain ⟨offs,certs⟩ := remove_fixed_offset (k:=k) (s:=s) (c:=c) kp
        (fun n (hn : n ∈ close c) => off n (cin hn)) (fun n hn =>
          ⟨b n,hb n (cin hn),(mem_filter.mp hn).2⟩)
      exact lower (t+1) (by omega) (Fin.snoc e c) N A (close c) (cin.trans sub) (cin.trans inc)
        free offs certs

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem weak_arity_density {r s t k : ℕ} (hs : s<r) (room : s+t≤r) (hk : s<k)
    (e : Fin t→ℕ) (_ep : ∀ i, 0<e i) (K : ℕ) (KP : 0<K) :
    ∃ C : ℕ, ∀ N (A S : Finset ℕ), S⊆range N → S⊆A → FullColumns.Free r A →
      (∀ n∈S, ∀i,n+e i∈A) → Erdos13Variable.Certificates A S e k s → K*S.card≤N+C := by
  obtain ⟨C,h⟩ := weak_arity_density_uniform r s k K hs hk KP
  exact ⟨C,h t room e⟩

end Erdos13WeakArity
end
section
namespace Erdos13Shorter
open Finset FullColumns Erdos13Variable Erdos13WeakArity
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem fixed_multiplier_sparse (r : ℕ) : FixedSparse r := by
  intro s hs k hk D dp
  let e : Fin 0 → ℕ := Fin.elim0
  obtain ⟨C,cap⟩ := weak_arity_density hs (t:=0) (by omega) hk e
    (fun i => i.elim0) D dp
  refine ⟨C,?_⟩
  intro N A F sub inc free props
  apply cap N A F sub inc free (fun _ _ i => i.elim0)
  intro n hn
  obtain ⟨b,mem,eq⟩ := props n hn
  exact ⟨b,mem,by simpa using eq⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem simultaneous_removal (r K : ℕ) (kp : 0<K) :
    ∃ C : ℕ, ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N → Free r A →
      ∃ B ⊆ A, K*(A \ B).card ≤ N+C ∧ ∀ s : ℕ, 0<s → s≤r → Free s B :=
  simultaneous_removal_of_fixed (fixed_multiplier_sparse r) K kp

end Erdos13Shorter
end
section
namespace OMA.Erdos13StrongResidues
open Finset
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma unique_zero_sumset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (x0 : 0∈X) (y0 : 0∈Y)
    (unique : ∀ x∈X, ∀ y∈Y, x+y=0 → x=0) :
    X.card+Y.card ≤ (X+Y).card+1 := by
  classical
  let H := (X+Y).addStab
  have ne := (show X.Nonempty from ⟨0,x0⟩).add (show Y.Nonempty from ⟨0,y0⟩)
  have h0 : 0∈H := (mem_addStab ne).mpr (by simp)
  have hneg (h : G) (hh : h∈H) : -h∈H := by
    apply (mem_addStab ne).mpr
    have e := (mem_addStab ne).mp hh
    calc -h +ᵥ (X+Y) = -h +ᵥ (h +ᵥ (X+Y)) := congrArg (-h +ᵥ ·) e.symm
         _ = X+Y := by rw [←add_vadd]; simp
  have xsub : X ⊆ X+H := fun x hx => by simpa using add_mem_add hx h0
  have ysub : Y ⊆ Y+H := fun y hy => by simpa using add_mem_add hy h0
  let L := (H.erase 0).filter (·∉X)
  let R := (H.erase 0).filter (fun x => ¬x∉X)
  have left : L ⊆ (X+H)\X := by
    intro x hx
    obtain ⟨hm,hn⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨by simpa using add_mem_add x0 (mem_erase.mp hm).2,hn⟩
  have right : R.card ≤ ((Y+H)\Y).card := by
    apply card_le_card_of_injOn (fun h : G => -h)
    · intro h hh
      obtain ⟨hm,hn⟩ := mem_filter.mp hh
      obtain ⟨nz,hi⟩ := mem_erase.mp hm
      refine mem_sdiff.mpr ⟨by simpa using add_mem_add y0 (hneg h hi),?_⟩
      intro hy
      exact nz (unique h (by simpa using hn) (-h) hy (by simp))
    · intro a _ b _ eq
      exact neg_injective eq
  have part : L.card+R.card=(H.erase 0).card := (H.erase 0).card_filter_add_card_filter_not (·∉X)
  have erase := card_erase_add_one h0
  have xc := card_sdiff_add_card_eq_card xsub
  have yc := card_sdiff_add_card_eq_card ysub
  have kn := add_kneser X Y
  change (X+H).card+(Y+H).card ≤ (X+Y).card+H.card at kn
  have lc := card_le_card left
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma some_nonzero_summands {G : Type*} [AddCommGroup G] [DecidableEq G]
    (R : Finset G) (n : ℕ) {x : G} (hx : x∈n • (insert 0 R)) :
    ∃ j≤n, x∈j • R := by
  induction n generalizing x with
  | zero => exact ⟨0,le_rfl,by simpa using hx⟩
  | succ n ih =>
    rw [succ_nsmul] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    obtain ⟨j,hj,uj⟩ := ih hu
    rcases mem_insert.mp hv with rfl|vr
    · exact ⟨j,by omega,by simpa using uj⟩
    · exact ⟨j+1,by omega,by rw [succ_nsmul]; exact add_mem_add uj vr⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma growth_without_short_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    (R : Finset G) {r : ℕ} (hr : 0<r)
    (avoid : ∀ j, 0<j → j≤r → (0:G)∉j • R) :
    r*R.card+1 ≤ (r • insert 0 R).card := by
  classical
  have no : (0:G)∉R := by simpa using avoid 1 (by decide) hr
  have step (n : ℕ) (nr : n≤r) : n*R.card+1 ≤ (n • insert 0 R).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih (by omega)
      let X := n • insert 0 R
      let Y := insert 0 R
      have yz : (0:G)∈Y := mem_insert_self _ _
      have xz : (0:G)∈X := by simpa using (nsmul_mem_nsmul (n:=n) yz)
      have unique (x) (hx : x∈X) (y) (hy : y∈Y) (eq : x+y=0) : x=0 := by
        rcases mem_insert.mp hy with rfl|hy
        · simpa using eq
        obtain ⟨j,hj,jx⟩ := some_nonzero_summands R n hx
        exact False.elim (avoid (j+1) (by omega) (by omega) (by rw [succ_nsmul,←eq]; exact add_mem_add jx hy))
      have up := unique_zero_sumset X Y xz yz unique
      change (n • insert 0 R).card+(insert 0 R).card≤((n • insert 0 R)+insert 0 R).card+1 at up
      rw [card_insert_of_notMem no] at up
      rw [succ_nsmul,Nat.succ_mul]
      omega
  exact step r le_rfl

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma original_residue_bound {r a : ℕ} (hr : 0<r) (ha : 0<a) (R : Finset (ZMod a))
    (avoid : ∀ j, 0<j → j≤r → (0:ZMod a)∉j • R) : r*R.card+1≤a := by
  let : NeZero a := ⟨ha.ne'⟩
  exact (growth_without_short_zero R hr avoid).trans (by simpa using (r • insert 0 R).card_le_univ)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem tail_bound {r a : ℕ} {A : Finset ℕ} (hr : 0<r) (ha : 0<a) (hain : a∈A)
    (strong : ∀ j, 0<j → j≤r → FullColumns.Free j A) :
    r*((A.filter (a<·)).image (·%a)).card+1 ≤ a := by
  let : NeZero a := ⟨ha.ne'⟩
  let B := A.filter (a<·)
  let R := B.image (fun b : ℕ => (b : ZMod a))
  have gap (j) (pos : 0<j) (small : j≤r) : (0:ZMod a)∉ j • R := by
    intro hz
    obtain ⟨f,hf⟩ := mem_nsmul.mp hz
    have pre (i) : ∃ b∈B,(b : ZMod a)= f i := mem_image.mp (f i).property
    choose b hb eq using pre
    apply strong j pos small a hain b (fun i => (mem_filter.mp (hb i)).1) (fun i => (mem_filter.mp (hb i)).2)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_sum,eq,List.sum_ofFn] using hf
  have h := original_residue_bound hr ha R gap
  have eq : R.image ZMod.val = B.image (·%a) := by
    dsimp [R]
    rw [image_image]
    exact image_congr fun x _ => ZMod.val_natCast a x
  have card : (B.image (·%a)).card=R.card := eq ▸ card_image_of_injective _ (ZMod.val_injective a)
  change r*(B.image (·%a)).card+1≤a
  simpa only [card] using h

end OMA.Erdos13StrongResidues
end
section
namespace Erdos13Smooth
open Finset FullColumns
def clean (u : ℕ) : Prop := u%6=1 ∨ u%6=5

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma strip_exists {x : ℕ} (xp : 0<x) (nd : ¬9∣x) :
    ∃ u i e : ℕ, clean u ∧ (e=1 ∨ e=3) ∧ x=u*2^i*e := by
  obtain ⟨i,v,odd,eq⟩:=Nat.exists_eq_two_pow_mul_odd xp.ne'
  obtain ⟨k,hk⟩:=odd
  by_cases yes:3∣v
  · obtain ⟨u,h⟩:=yes
    have no : ¬3∣u := by
      rintro ⟨j,hj⟩
      apply nd
      exact ⟨2^i*j,by rw [eq,h,hj];ring⟩
    refine ⟨u,i,3,by unfold clean;omega,Or.inr rfl,by rw [eq,h];ring⟩
  · exact ⟨v,i,1,by unfold clean;omega,Or.inl rfl,by rw [eq];ring⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma small_pair {s x y : ℕ} {A : Finset ℕ} (strong : ∀ t,0<t → t≤3 → Free t A)
    (xs : s*x∈A) (ys : s*y∈A) (sp : 0<s) (xp : 0<x) (x3 : x≤3) (xy : x<y) : False := by
  apply strong x xp x3 (s*x) xs (fun _=>s*y) (fun _=>ys)
    (fun _=>Nat.mul_lt_mul_of_pos_left xy sp)
  exact ⟨y,by simp;ring⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma strip_unique {A : Finset ℕ} (strong : ∀ t,0<t → t≤3 → Free t A)
    {u i j e f : ℕ} (up : 0<u) (ep : 0<e) (fp : 0<f) (es : e≤3) (fs : f≤3)
    (x : u*2^i*e∈A) (y : u*2^j*f∈A) : u*2^i*e=u*2^j*f := by
  have order {i j e f : ℕ} (ord : i≤j) (ep : 0<e) (fp : 0<f) (es : e≤3)
      (x : u*2^i*e∈A) (y : u*2^j*f∈A) : u*2^i*e=u*2^j*f := by
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le ord
    let s:=u*2^i
    let z:=2^l*f
    have sp : 0<s:=by dsimp [s];positivity
    have zp : 0<z:=by dsimp [z];positivity
    have eq : u*2^(i+l)*f=s*z:=by simp [s,z,pow_add,Nat.mul_assoc]
    rw [eq] at y ⊢
    rcases lt_trichotomy e z with h|h|h
    · exact False.elim (small_pair strong x y sp ep es h)
    · rw [h]
    · exact False.elim (small_pair strong y x sp zp (h.le.trans es) h)
  rcases Nat.le_total i j with ij|ji
  · exact order ij ep fp es x y
  · exact (order ji fp ep fs y x).symm

end Erdos13Smooth
end
section
namespace Erdos13HalfOccupied
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma count_by_period (q t s : ℕ) (hs : s ≤ q) (R : Finset ℕ) :
    ∀ (v : ℕ) (B : Finset ℕ), B ⊆ Ico v (v + (t * q + s)) →
      (∀ b ∈ B, b % q ∈ R) → B.card ≤ t * R.card + min s R.card := by
  classical
  have one (v : ℕ) (B : Finset ℕ) (hI : B ⊆ Ico v (v+q))
      (hR : ∀ b ∈ B, b % q ∈ R) : B.card ≤ R.card := by
    apply card_le_card_of_injOn (fun x : ℕ => x % q) hR
    exact (Nat.mod_injOn_Ico v q).mono (by exact_mod_cast hI)
  induction t with
  | zero =>
    intro v B hI hR
    simp only [Nat.zero_mul, Nat.zero_add] at hI ⊢
    apply le_min
    · have := card_le_card hI
      simpa using this
    · apply one v B _ hR
      exact hI.trans (Ico_subset_Ico_right (by omega))
  | succ t ih =>
    intro v B hI hR
    let P := B.filter (fun b => b < v+q)
    let Q := B.filter (fun b => ¬b < v+q)
    have hP : P.card ≤ R.card := by
      apply one v P
      · intro x hx
        have h := mem_filter.mp hx
        exact mem_Ico.mpr ⟨(mem_Ico.mp (hI h.1)).1, h.2⟩
      · intro x hx
        exact hR x (mem_filter.mp hx).1
    have hQ : Q.card ≤ t * R.card + min s R.card := by
      apply ih (v+q) Q
      · intro x hx
        have h := mem_filter.mp hx
        have hi := mem_Ico.mp (hI h.1)
        rw [Nat.succ_mul] at hi
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro x hx
        exact hR x (mem_filter.mp hx).1
    have hab := B.card_filter_add_card_filter_not (fun b => b < v+q)
    change P.card + Q.card = B.card at hab
    rw [Nat.succ_mul]
    omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma small_period_or_near {m q c b : ℕ} (hq : 0 < q)
    (hqm : q ≤ m) (he : 3*c ≤ q+1) (major : m < 2*b)
    (cap : b ≤ (m / q) * c + min (m % q) c) :
    q ≤ 4 ∨ (3*m / 4 - 2 ≤ q ∧ q ≤ 3*m / 4 + 2) := by
  by_cases hsmall : q ≤ 4
  · exact Or.inl hsmall
  right
  let t := m/q
  let s := m%q
  have dec : s + t*q = m := by
    dsimp [s, t]
    simpa only [Nat.mul_comm] using Nat.mod_add_div m q
  have hs : s < q := Nat.mod_lt _ hq
  have hcap : b ≤ t*c + min s c := cap
  have ht : t ≤ 1 := by
    by_contra! high
    have h2c : 2*c ≤ q := by omega
    have hdiff : 2*(q-2*c) ≤ t*(q-2*c) := Nat.mul_le_mul_right _ high
    rw [Nat.mul_sub] at hdiff
    have aux : t*(2*c) ≤ t*q := Nat.mul_le_mul_left t h2c
    have ident : t*(2*c) = 2*(t*c) := by ring
    have hd : t*(q-2*c) = t*q-t*(2*c) := Nat.mul_sub _ _ _
    have hmin : 2*min s c ≤ s+c := by omega
    omega
  have hone : t = 1 := Nat.le_antisymm ht (Nat.div_pos hqm hq)
  rw [hone, Nat.one_mul] at dec hcap
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma force_large_divisor {r m q a v : ℕ} (hr : 3 ≤ r) (hq : 0 < q)
    (hqa : q ≤ a) (B : Finset ℕ) (hB : B ⊆ Ico v (v+m))
    (major : m < 2*B.card)
    (quotient : r * (B.image (fun x => x%q)).card ≤ q + r - 2) :
    q ∈ range 5 ∪ Icc (3*m / 4 - 2) (3*m / 4 + 2) ∨
      (m < q ∧ r*B.card ≤ a+r-2) := by
  classical
  let R := B.image (fun x => x%q)
  have hR (b) (hb : b ∈ B) : b%q ∈ R := mem_image_of_mem _ hb
  change r * R.card ≤ q+r-2 at quotient
  by_cases hqm : q ≤ m
  · left
    have h3 : 3 * R.card ≤ q + 1 := by
      by_cases hc : R.card = 0
      · simp [hc]
      have hr3 := Nat.mul_le_mul_right (R.card-1) hr
      rw [Nat.mul_sub, Nat.mul_sub] at hr3
      have hrc : r ≤ r*R.card := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left r (show 1 ≤ R.card by omega)
      omega
    have rem := Nat.mod_add_div m q
    have dec : m / q * q + m % q = m := by
      simpa only [Nat.mul_comm, Nat.add_comm] using rem
    have hI : B ⊆ Ico v (v + (m/q*q + m%q)) := by simpa only [dec] using hB
    have cap := count_by_period q (m/q) (m%q) (Nat.mod_lt _ hq).le R v B hI hR
    rcases small_period_or_near hq hqm h3 major cap with h | h
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_Icc.mpr h)
  · right
    refine ⟨by omega, ?_⟩
    have hinj : (B : Set ℕ).InjOn (fun x => x % q) := by
      apply (Nat.mod_injOn_Ico v q).mono
      intro b hb
      have := mem_Ico.mp (hB hb)
      exact mem_Ico.mpr ⟨this.1, by omega⟩
    have heq : R.card = B.card := card_image_of_injOn hinj
    rw [heq] at quotient
    omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma exceptional_card (m : ℕ) :
    (range 5 ∪ Icc (3*m/4-2) (3*m/4+2)).card ≤ 10 := by
  have h := card_union_le (range 5) (Icc (3*m/4-2) (3*m/4+2))
  simp only [card_range, Nat.card_Icc] at h
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma exceptional_elements (A : Finset ℕ) (f : ℕ → ℕ) (m : ℕ)
    (divides : ∀ a ∈ A, f a ∣ a)
    (only_here : ∀ a ∈ A, ∀ b ∈ A, a < b → ¬ f a ∣ b) :
    (A.filter (fun a => f a ∈ range 5 ∪ Icc (3*m/4-2) (3*m/4+2))).card ≤ 10 := by
  classical
  refine le_trans (card_le_card_of_injOn f ?_ ?_) (exceptional_card m)
  · intro a ha
    exact (mem_filter.mp ha).2
  · intro a ha b hb hfb
    have ha' := (mem_filter.mp ha).1
    have hb' := (mem_filter.mp hb).1
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (only_here a ha' b hb' h (hfb.symm ▸ divides b hb'))
    · exact h
    · exact False.elim (only_here b hb' a ha' h (hfb ▸ divides a ha'))

end Erdos13HalfOccupied
end
section
namespace Erdos13SignedCores
open Finset FullColumns
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def oneChoice (C R : Finset G) (d : ℕ) := C.filter (fun x=>d • x∈R)

def twoChoice (C R : Finset G) (d : ℕ) := C.filter (fun x=>d • x∈R ∨ (2*d) • x∈R)

def missed (C R : Finset G) (d : ℕ) := C.filter (fun x=>d • x∉R ∧ -(d • x)∉R)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem signed_counts (C R : Finset G) (d : ℕ) (symm : ∀ x∈C,-x∈C)
    (pair : ∀ x∈R,-x∉R) (triple : ∀ x∈R,∀ y∈R,-(x+y)∉R) :
    2*(oneChoice C R d).card+(missed C R d).card≤C.card ∧
    2*(twoChoice C R d).card≤C.card := by
  classical
  let P := oneChoice C R d
  let T := twoChoice C R d
  let M := missed C R d
  have ref {S : Finset G} (hs : S⊆C) : -S⊆C := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hx
    exact symm _ (hs hy)
  have alt (x : G) (hx : x∈T) : d • x∈R ∨ (d • x)+(d • x)∈R := by
    simpa only [twoChoice,T,mul_nsmul,two_nsmul,nsmul_add] using (mem_filter.mp hx).2
  have tt : Disjoint T (-T) := disjoint_left.mpr (by
    intro x hx hn
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hn
    have a := alt y hy
    have b := alt (-y) hx
    simp only [smul_neg,←neg_add] at b
    rcases a with a|a <;> rcases b with b|b
    · exact pair _ a b
    · exact triple _ a _ a b
    · have h := triple _ b _ b
      exact h (by simpa only [←neg_add,neg_neg] using a)
    · exact pair _ a b)
  have ti : T⊆C := filter_subset _ _
  have tc := card_le_card (union_subset ti (ref ti))
  rw [card_union_of_disjoint tt,card_neg] at tc
  have pi : P⊆T := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,Or.inl (mem_filter.mp hx).2⟩
  have pp : Disjoint P (-P) := tt.mono pi (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hx
    exact mem_neg.mpr ⟨y,pi hy,rfl⟩)
  have pm : Disjoint (P∪-P) M := disjoint_left.mpr (by
    intro x hx hm
    obtain ⟨_,l,h⟩ := mem_filter.mp hm
    rcases mem_union.mp hx with hx|hx
    · exact l (mem_filter.mp hx).2
    · obtain ⟨y,hy,rfl⟩ := mem_neg.mp hx
      exact h (by simpa using (mem_filter.mp hy).2))
  have pc : P⊆C := filter_subset _ _
  have cnt := card_le_card (union_subset (union_subset pc (ref pc)) (show M⊆C from filter_subset _ _))
  rw [card_union_of_disjoint pm,card_union_of_disjoint pp,card_neg] at cnt
  change 2*P.card+M.card≤C.card ∧ 2*T.card≤C.card
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem periodic_cap {q : ℕ} [NeZero q] (T : Finset (ZMod q)) (v t : ℕ) (S : Finset ℕ)
    (sub : S⊆Ioc v (v+t*q)) (allowed : ∀ x∈S,(x : ZMod q)∈T) : S.card≤t*T.card := by
  let R := T.image ZMod.val
  have fit : S⊆Ico (v+1) ((v+1)+(t*q+0)) := by
    intro x hx
    obtain ⟨l,h⟩ := mem_Ioc.mp (sub hx)
    exact mem_Ico.mpr ⟨l,by omega⟩
  have count := Erdos13HalfOccupied.count_by_period q t 0 (by omega) R (v+1) S fit
    (fun x hx=>by simpa [R,ZMod.val_natCast] using mem_image_of_mem ZMod.val (allowed x hx))
  have same : R.card=T.card := card_image_of_injective _ (ZMod.val_injective q)
  simpa [same] using count

end Erdos13SignedCores
end
section
namespace Erdos13SignedCores
open Finset FullColumns Erdos13Smooth
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem weighted_strip {q : ℕ} [NeZero q] (d n : ℕ) (A W : Finset ℕ) (C R : Finset (ZMod q))
    (cleanC : ∀ u : ℕ,clean u → (u : ZMod q)∈C) (symm : ∀ x∈C,-x∈C)
    (pair : ∀ x∈R,-x∉R) (triple : ∀ x∈R,∀ y∈R,-(x+y)∉R)
    (sub : A⊆Icc 1 (12*(n*q))) (nd : ∀ x∈A,¬9∣x)
    (strong : ∀ j,0<j → j≤3 → Free j A) (supp : ∀ x∈A,d • (x : ZMod q)∈R)
    (wsub : W⊆Icc 1 (12*(n*q))) (wodd : ∀ x∈W,Odd x ∧ ¬9∣x)
    (ws : ∀ x∈W,d • (x : ZMod q)∉R ∧ -(d • (x : ZMod q))∉R) :
    8*A.card+W.card≤64*n*C.card := by
  classical
  have decomp (x) (hx : x∈A) := strip_exists (mem_Icc.mp (sub hx)).1 (nd _ hx)
  choose! u i e data using decomp
  let V := A.image u
  have inject : V.card=A.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    obtain ⟨ux,ex,xf⟩ := data x hx
    obtain ⟨uy,ey,yf⟩ := data y hy
    change u x=u y at eq
    have xx : u x*2^(i x)*e x∈A := xf ▸ hx
    have yy : u x*2^(i y)*e y∈A := by rw [eq,←yf]; exact hy
    have same := strip_unique strong (by unfold clean at ux; omega : 0<u x)
      (by omega : 0<e x) (by omega : 0<e y) (by omega : e x≤3) (by omega : e y≤3) xx yy
    rwa [←xf,eq,←yf] at same
  have info (z) (hz : z∈V) : clean z ∧ ∃ k,0<k ∧ z*k∈A := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨uz,ee,eq⟩ := data x hx
    exact ⟨uz,2^(i x)*e x,Nat.mul_pos (by positivity) (by omega),by simpa [←Nat.mul_assoc,←eq] using hx⟩
  let t := n*q
  let S (l h : ℕ) := Ioc (l*t) (h*t) ∩ V
  let P := oneChoice C R d
  let T := twoChoice C R d
  let F := oneChoice C R (3*d)
  let M := missed C R d
  let L := missed C R (3*d)
  have classified (z k : ℕ) (cz : clean z) (h : z*k∈A) :
      (k=1 → (z : ZMod q)∈P) ∧ (k≤2 → 0<k → (z : ZMod q)∈T) ∧ (k=3 → (z : ZMod q)∈F) := by
    have c := cleanC _ cz
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact mem_filter.mpr ⟨c,by simpa using supp _ h⟩
    · intro le pos
      rcases (by omega : k=1 ∨ k=2) with rfl|rfl
      · exact mem_filter.mpr ⟨c,Or.inl (by simpa using supp _ h)⟩
      · exact mem_filter.mpr ⟨c,Or.inr (by simpa [nsmul_eq_mul,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc] using supp _ h)⟩
    · rintro rfl
      exact mem_filter.mpr ⟨c,by simpa [nsmul_eq_mul,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc] using supp _ h⟩
  have kn {z k : ℕ} (h : z*k∈A) (l h₀ : ℕ) (zl : l*t<z) (span : l*(h₀+1)=12) : k≤h₀ := by
    by_contra! ge
    have t₁ := Nat.mul_le_mul_left z ge
    have t₂ := Nat.mul_lt_mul_of_pos_right zl (by omega : 0<h₀+1)
    have max := (mem_Icc.mp (sub h)).2
    have exactSpan := congrArg (·*t) span
    change z*k≤12*t at max
    nlinarith only [t₁,t₂,max,exactSpan]
  have cap (l j : ℕ) (B : Finset (ZMod q)) (tags : ∀ z∈S l (l+j),(z : ZMod q)∈B) :
      (S l (l+j)).card≤(j*n)*B.card := periodic_cap B (l*t) (j*n) _ (by
        intro z hz
        obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_inter.mp hz).1
        refine mem_Ioc.mpr ⟨lo,?_⟩
        dsimp [t] at *
        nlinarith only [hi]) tags
  have h0 := cap 0 3 C (fun z hz=>cleanC _ (info z (mem_inter.mp hz).2).1)
  have h1 := cap 3 1 (T∪F) (by
    intro z hz
    obtain ⟨cz,k,kp,h⟩ := info z (mem_inter.mp hz).2
    have le := kn h 3 3 (mem_Ioc.mp (mem_inter.mp hz).1).1 (by decide)
    have cl := classified z k cz h
    by_cases lt : k≤2
    · exact mem_union_left _ (cl.2.1 lt kp)
    · exact mem_union_right _ (cl.2.2 (by omega)))
  have h2 := cap 4 2 T (by
    intro z hz
    obtain ⟨cz,k,kp,h⟩ := info z (mem_inter.mp hz).2
    exact (classified z k cz h).2.1 (kn h 4 2 (mem_Ioc.mp (mem_inter.mp hz).1).1 (by decide)) kp)
  have h3 := cap 6 6 P (by
    intro z hz
    obtain ⟨cz,k,kp,h⟩ := info z (mem_inter.mp hz).2
    have le := kn h 6 1 (mem_Ioc.mp (mem_inter.mp hz).1).1 (by decide)
    exact (classified z k cz h).1 (by omega))
  have cover : V⊆S 0 3∪S 3 4∪S 4 6∪S 6 12 := by
    intro z hz
    obtain ⟨cz,k,kp,h⟩ := info z hz
    have lower : 0<z := by unfold clean at cz; omega
    have top : z≤12*t := (Nat.le_mul_of_pos_right z kp).trans (mem_Icc.mp (sub h)).2
    simp only [S,mem_inter,mem_union,mem_Ioc,hz,and_true,zero_mul]
    omega
  have card_cover := card_le_card cover
  have bumps := Nat.mul_le_mul_left n (card_union_le T F)
  have ab : A.card≤n*(3*C.card+3*T.card+F.card+6*P.card) := by
    nlinarith only [card_cover,inject,card_union_le (S 0 3) (S 3 4),card_union_le (S 0 3∪S 3 4) (S 4 6),
      card_union_le (S 0 3∪S 3 4∪S 4 6) (S 6 12),h0,h1,h2,h3,bumps]
  let W₁ := W.filter (fun x=>¬3∣x)
  let W₃ := W.filter (fun x=>3∣x)
  have wc₁ := periodic_cap M 0 (12*n) W₁ (by
    intro x hx
    have hh := mem_Icc.mp (wsub (mem_filter.mp hx).1)
    exact mem_Ioc.mpr ⟨hh.1,by nlinarith only [hh.2]⟩) (by
      intro x hx
      obtain ⟨w,no⟩ := mem_filter.mp hx
      obtain ⟨k,hk⟩ := (wodd x w).1
      exact mem_filter.mpr ⟨cleanC x (by unfold clean; omega),(ws x w)⟩)
  let Y := W₃.image (·/3)
  have cy : Y.card=W₃.card := card_image_of_injOn (by
    intro x hx y hy eq
    have a := Nat.div_mul_cancel (mem_filter.mp hx).2
    have b := Nat.div_mul_cancel (mem_filter.mp hy).2
    change x/3=y/3 at eq
    omega)
  have wc₃ := periodic_cap L 0 (4*n) Y (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hh := mem_Icc.mp (wsub (mem_filter.mp hx).1)
    have ee := Nat.div_mul_cancel (mem_filter.mp hx).2
    exact mem_Ioc.mpr ⟨by omega,by nlinarith only [hh.2,ee]⟩) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨w,div⟩ := mem_filter.mp hx
      obtain ⟨odd,nd⟩ := wodd x w
      obtain ⟨b,hb⟩ := odd
      have ee := Nat.div_mul_cancel div
      have eq : ((3*d) • ((x/3 : ℕ) : ZMod q))=d • (x : ZMod q) := by
        have e := congrArg (fun y : ℕ=>(y : ZMod q)) ee
        simp only [Nat.cast_mul] at e
        simp only [nsmul_eq_mul,Nat.cast_mul]
        rw [←e]
        ring
      exact mem_filter.mpr ⟨cleanC _ (by unfold clean; omega),by rw [eq]; exact ws x w⟩)
  have part : W₃.card+W₁.card=W.card := W.card_filter_add_card_filter_not (fun x=>3∣x)
  obtain ⟨one,two⟩ := signed_counts C R d symm pair triple
  obtain ⟨three,_⟩ := signed_counts C R (3*d) symm pair triple
  change 2*P.card+M.card≤C.card at one
  change 2*F.card+L.card≤C.card at three
  change 2*T.card≤C.card at two
  have pc := card_le_card (show P⊆T from fun x hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,Or.inl (mem_filter.mp hx).2⟩)
  rw [cy] at wc₃
  nlinarith only [ab,wc₁,wc₃,part,Nat.mul_le_mul_left n one,Nat.mul_le_mul_left n two,
    Nat.mul_le_mul_left n three,Nat.mul_le_mul_left n pc]

end Erdos13SignedCores
end
section
namespace OMA.Erdos13UpperShell
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem count_residues_in_blocks {B : Finset ℕ} {a d k : ℕ} (hd : 0 < d)
    (hs : B ⊆ Ioc a (a + k*d)) :
    B.card ≤ k * (B.image (fun x => x % d)).card := by
  classical
  let f := fun x : ℕ => ((x - (a+1)) / d, x % d)
  have bound : B.card ≤ ((range k) ×ˢ (B.image fun x => x % d)).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      have h := mem_Ioc.mp (hs hx)
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by omega)),
        mem_image_of_mem _ hx⟩
    · intro x hx y hy he
      have hx' := mem_Ioc.mp (hs hx)
      have hy' := mem_Ioc.mp (hs hy)
      have eqD : (x - (a+1))/d = (y - (a+1))/d := congrArg Prod.fst he
      have eqM : x ≡ y [MOD d] := congrArg Prod.snd he
      have eqP : (x-(a+1)) % d = (y-(a+1)) % d :=
        Nat.ModEq.sub_right (by omega) (by omega) eqM
      have eqT := Nat.mod_add_div (x-(a+1)) d
      rw [eqD, eqP, Nat.mod_add_div] at eqT
      omega
  simpa [card_product] using bound

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem upper_shell_tail {r a d N : ℕ} (hr : 2 ≤ r) (ha : N ≤ 2*a)
    (han : a ≤ N) (hd : 16*r < d) (hdvd : d ∣ a) (B : Finset ℕ)
    (hs : B ⊆ Ioc a N) (hres : r * (B.image (fun x => x%d)).card ≤ d + r - 2) :
    (r+1)*B.card ≤ N + 16*r := by
  have hpos : 0 < d := by omega
  obtain ⟨h, hh⟩ := hdvd
  let R := B.image (fun x => x%d)
  change r*R.card ≤ d+r-2 at hres
  have hres' : r*R.card ≤ d+r := by omega
  by_cases hsmall : h ≤ 16
  · have cover : B ⊆ Ioc a (a+h*d) := by
      intro x hx
      have hb := mem_Ioc.mp (hs hx)
      rw [mul_comm h d, ← hh]
      exact mem_Ioc.mpr ⟨hb.1, by omega⟩
    have cnt : B.card ≤ h*R.card := count_residues_in_blocks hpos cover
    have hc := Nat.mul_le_mul_left r cnt
    have hk := Nat.mul_le_mul_left h hres'
    have hrh := Nat.mul_le_mul_right r hsmall
    have len := card_le_card hs
    rw [Nat.card_Ioc] at len
    have len' : B.card + a ≤ N := by omega
    nlinarith only [hc, hk, hrh, len', hh]
  · let q := (N-a)/d
    have hq : q*d ≤ N-a := Nat.div_mul_le_self _ _
    have len : N-a < (q+1)*d := by
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.mod_add_div (N-a) d
      have := Nat.mod_lt (N-a) hpos
      change N-a < (N-a)/d*d + d
      rw [Nat.mul_comm ((N-a)/d) d]
      omega
    have cnt : B.card ≤ (q+1)*R.card := by
      apply count_residues_in_blocks hpos
      intro x hx
      have hb := mem_Ioc.mp (hs hx)
      exact mem_Ioc.mpr ⟨hb.1, by omega⟩
    have hc := Nat.mul_le_mul_left r cnt
    have hk := Nat.mul_le_mul_left (q+1) hres'
    have hqr := Nat.mul_le_mul_left q (show 16*r ≤ d by omega)
    have hdb := Nat.mul_le_mul_left d (show 16 ≤ h by omega)
    have hL : (N-a) + a = N := by omega
    have h2 := Nat.mul_le_mul_right B.card hr
    nlinarith only [hc, hk, hqr, hdb, hq, hh, hL, ha, han, h2, Nat.zero_le N, Nat.zero_le r]

end OMA.Erdos13UpperShell
end
section
namespace Erdos13Smooth
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma clean_period {q d v s : ℕ} (qp : 0<q) (six : Nat.Coprime 6 q) (unit : q.Coprime d)
    (X R : Finset ℕ) (fit : X⊆Ioc v (v+s*(6*q)))
    (hit : ∀ x∈X,clean x ∧ (d*x)%q∈R) : X.card≤2*R.card*s := by
  classical
  let V:=X.image (·%(6*q))
  let P:Finset ℕ:={1,5}
  have pq : 0<6*q:=by positivity
  have count : X.card≤ s*V.card:=OMA.Erdos13UpperShell.count_residues_in_blocks pq fit
  have vc : V.card≤(P×ˢR).card := by
    apply card_le_card_of_injOn (fun z : ℕ=>(z%6,(d*z)%q))
    · intro z hz
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
      obtain ⟨good,mem⟩:=hit x hx
      have same:=Nat.mod_modEq x (6*q)
      have m6 : x%(6*q) ≡ x [MOD 6]:=same.of_dvd (dvd_mul_right _ _)
      have mq : x%(6*q) ≡ x [MOD q]:=same.of_dvd (dvd_mul_left _ _)
      apply mem_product.mpr
      constructor
      · change (x%(6*q))%6∈P
        rw [show (x%(6*q))%6=x%6 from m6]
        simpa [P,clean] using good
      · change (d*(x%(6*q)))%q∈R
        rwa [show (d*(x%(6*q)))%q=(d*x)%q from mq.mul_left d]
    · intro x hx y hy eq
      have m6 : x≡y [MOD 6]:=congrArg Prod.fst eq
      have md : d*x≡d*y [MOD q]:=congrArg Prod.snd eq
      have mq:=Nat.ModEq.cancel_left_of_coprime unit md
      have m:=(Nat.modEq_and_modEq_iff_modEq_mul six).mp ⟨m6,mq⟩
      obtain ⟨a,_,rfl⟩:=mem_image.mp hx
      obtain ⟨b,_,rfl⟩:=mem_image.mp hy
      simpa [Nat.ModEq] using m
  have sz : P.card=2:=by decide
  rw [card_product,sz] at vc
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using count.trans (Nat.mul_le_mul_left s vc)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma clean_count {n : ℕ} (X : Finset ℕ) (fit : X⊆Ioc 0 (6*n))
    (ok : ∀ x∈X,clean x) : X.card≤2*n := by
  have h:=clean_period (q:=1) (d:=1) (v:=0) (s:=n) (by decide) (by decide) (by decide) X {0}
    (by simpa [Nat.mul_comm] using fit) (fun x hx=>⟨ok x hx,by simp [Nat.mod_one]⟩)
  simpa using h

end Erdos13Smooth
end
section
namespace Erdos13SignedCores
open Finset FullColumns Erdos13Smooth
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem split_nine (X : Finset ℕ) (N : ℕ) (sub : X⊆Icc 1 (9*N)) :
    let B := (Icc 1 N).filter (fun x=>9*x∈X)
    X.card≤(X.filter (fun x=>¬9∣x)).card+B.card := by
  classical
  intro B
  have inc : X.filter (fun x=>9∣x)⊆B.image (9*·) := by
    intro x hx
    obtain ⟨xm,⟨u,rfl⟩⟩ := mem_filter.mp hx
    obtain ⟨l,h⟩ := mem_Icc.mp (sub xm)
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,xm⟩,rfl⟩
  have bound := (card_le_card inc).trans card_image_le
  have part := X.card_filter_add_card_filter_not (fun x=>9∣x)
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem weighted_periods {q : ℕ} [NeZero q] (C R : Finset (ZMod q))
    (cleanC : ∀ u : ℕ,clean u → (u : ZMod q)∈C) (symm : ∀ x∈C,-x∈C)
    (pair : ∀ x∈R,-x∉R) (triple : ∀ x∈R,∀ y∈R,-(x+y)∉R) (card : 3*C.card≤q)
    (n J : ℕ) : ∀ (d : ℕ) (A W : Finset ℕ),
    let N := 12*(n*q)*9^J
    A⊆Icc 1 N → (∀ j,0<j → j≤3 → Free j A) → (∀ x∈A,d • (x : ZMod q)∈R) →
    W⊆Icc 1 N → (∀ x∈W,Odd x) → (∀ x∈W,d • (x : ZMod q)∉R ∧ -(d • (x : ZMod q))∉R) →
    8*A.card+W.card≤2*N+9*(12*(n*q)) := by
  classical
  induction J with
  | zero =>
    intro d A W N sub _ _ wsub _ _
    have l := card_le_card sub
    have h := card_le_card wsub
    simp only [Nat.card_Icc,Nat.add_one_sub_one,N,pow_zero,mul_one] at *
    omega
  | succ J ih =>
    intro d A W N sub strong supp wsub odd ws
    let M := 12*(n*q)*9^J
    have nd : N=9*M := by dsimp [N,M]; ring
    let H (X : Finset ℕ) := X.filter (fun x=>¬9∣x)
    let B (X : Finset ℕ) := (Icc 1 M).filter (fun x=>9*x∈X)
    have split (X) (inc : X⊆Icc 1 N) : X.card≤(H X).card+(B X).card :=
      split_nine X M (nd ▸ inc)
    have scale (x : ℕ) : (9*d) • (x : ZMod q)=d • ((9*x : ℕ) : ZMod q) := by
      simp only [nsmul_eq_mul,Nat.cast_mul]
      ring
    have small := ih (9*d) (B A) (B W) (filter_subset _ _)
      (by
        intro j jp jr a ha b hb gt dv
        apply strong j jp jr (9*a) (mem_filter.mp ha).2 (fun i=>9*b i) (fun i=>(mem_filter.mp (hb i)).2)
          (fun i=>by have := gt i; omega)
        rw [←mul_sum]
        exact Nat.mul_dvd_mul_left _ dv)
      (fun x hx=>scale x ▸ supp _ (mem_filter.mp hx).2) (filter_subset _ _)
      (fun x hx=>by have h := odd _ (mem_filter.mp hx).2; obtain ⟨k,hk⟩ := h; exact Nat.odd_iff.mpr (by omega))
      (fun x hx=>by rw [scale]; exact ws _ (mem_filter.mp hx).2)
    change 8*(B A).card+(B W).card≤2*M+9*(12*(n*q)) at small
    let s := 9^(J+1)*n
    have he : N=12*(s*q) := by dsimp [N,s]; ring
    have piece := weighted_strip d s (H A) (H W) C R cleanC symm pair triple
      (he ▸ ((filter_subset _ _).trans sub)) (fun x hx=>(mem_filter.mp hx).2)
      (fun j jp jr a ha b hb=>strong j jp jr a (mem_filter.mp ha).1 b (fun i=>(mem_filter.mp (hb i)).1))
      (fun x hx=>supp _ (mem_filter.mp hx).1) (he ▸ ((filter_subset _ _).trans wsub))
      (fun x hx=>⟨odd _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
      (fun x hx=>ws _ (mem_filter.mp hx).1)
    have ar : 64*s*C.card≤16*M := by
      have lim := Nat.mul_le_mul_left (192*(9^J*n)) card
      dsimp [s,M]
      rw [pow_succ]
      nlinarith only [lim]
    have a := split A sub
    have w := split W wsub
    omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem clean_support (p : ℕ) [NeZero (6*p)] :
    ∃ C : Finset (ZMod (6*p)), (∀ u : ℕ,clean u → (u : ZMod (6*p))∈C) ∧
      (∀ x∈C,-x∈C) ∧ 3*C.card≤6*p := by
  classical
  let C := univ.filter (fun x : ZMod (6*p)=>clean x.val)
  have qpos : 0<6*p := NeZero.pos _
  refine ⟨C,?_,?_,?_⟩
  · intro u cu
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold clean at *
    simpa only [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by omega : 6∣6*p)] using cu
  · intro x hx
    have cx := (mem_filter.mp hx).2
    have nz : x≠0 := by
      rintro rfl
      simp [clean] at cx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold clean at *
    letI : NeZero x := ⟨nz⟩
    rw [ZMod.val_neg_of_ne_zero x]
    have lt := x.val_lt
    omega
  · let T := C.image ZMod.val
    have ct : T.card=C.card := card_image_of_injective _ (ZMod.val_injective _)
    have c (x) (hx : x∈T) : clean x := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    have bound := clean_count (n:=p) T (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have cy := (mem_filter.mp hy).2
      unfold clean at cy
      exact mem_Ioc.mpr ⟨by omega,y.val_lt.le⟩) c
    omega

end Erdos13SignedCores
end
section
namespace ThirdStrip
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma free_wider {r a X : ℕ} {A P S : Finset ℕ}
    (both : ∀ u ∈ P, ∀ k ∈ Icc 1 2, k*a+u ∈ A) (free : Free r A)
    (sub : S ⊆ P) (band : ∀ u ∈ S, 0 < u ∧ u ≤ X ∧ r*X < (2*r+1)*u) :
    Free r S := by
  intro u hu b hb hlt hd
  obtain ⟨k, hk⟩ := hd
  have lower : r*u ≤ ∑ i, b i := by
    simpa using sum_le_sum (s := (univ : Finset (Fin r))) (f := fun _ => u)
      (g := b) (fun i _ => (hlt i).le)
  have upper : ∑ i, b i ≤ r*X := by
    simpa using sum_le_sum (s := (univ : Finset (Fin r))) (f := b)
      (g := fun _ => X) (fun i _ => (band _ (hb i)).2.1)
  have eq : ∑ i, b i = k*u := by simpa [Nat.mul_comm] using hk
  rw [eq] at lower upper
  have bound : k ≤ r*2 := by
    have hlt' : k*u < (2*r+1)*u := lt_of_le_of_lt upper (band _ hu).2.2
    have hh : k < 2*r+1 := Nat.lt_of_mul_lt_mul_right hlt'
    omega
  exact lift_forbidden (by decide : 0 < 2) both free (sub hu) b
    (fun i => sub (hb i)) hlt (Nat.le_of_mul_le_mul_right lower (band _ hu).1) bound eq

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma complete_half {r a C D : ℕ} (hr : 3 ≤ r) {A P : Finset ℕ}
    (both : ∀ u ∈ P, ∀ k ∈ Icc 1 2, k*a+u ∈ A) (free : Free r A)
    (wide : ∀ (X : ℕ) (S : Finset ℕ), (∀ x ∈ S, 0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X) →
      Free r S → (r+1)*S.card ≤ X+C)
    (within : ∀ u ∈ P, u ≤ D) :
    2*P.card ≤ D + (24*(C+1)+2) := by
  classical
  let F (t : ℕ) := P.filter fun u => u ≤ t
  have inductionBound (X : ℕ) : 2*(F X).card ≤ X + (24*(C+1)+2) := by
    induction X using Nat.strong_induction_on with
    | h X ih =>
      by_cases small : X ≤ 24*(C+1)
      · have incl : F X ⊆ range (X+1) := by
          intro x hx
          exact mem_range.mpr (by have hh := (mem_filter.mp hx).2; omega)
        have cc := card_le_card incl
        rw [card_range] at cc
        omega
      let t := if r = 3 then 11*X/24 else X/2
      have ht : t < X := by dsimp [t]; split_ifs <;> omega
      let S := (F X).filter fun x => t < x
      have data (x : ℕ) (hx : x ∈ S) :
          0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X ∧ r*X < (2*r+1)*x := by
        obtain ⟨hFx, htx⟩ := mem_filter.mp hx
        have hxX := (mem_filter.mp hFx).2
        by_cases h3 : r = 3
        · subst r
          simp only [t, if_true] at htx
          constructor
          · omega
          constructor
          · omega
          constructor
          · exact hxX
          · omega
        · simp only [t, if_neg h3] at htx
          have hX : X ≤ 2*x := by omega
          have hh := Nat.mul_le_mul_left r hX
          have hxpos : 0 < x := by omega
          exact ⟨hxpos, by nlinarith only [hh, Nat.zero_le X], hxX, by nlinarith only [hh, hxpos]⟩
      have incl : S ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
      have count := wide X S (fun x hx => ⟨(data x hx).1, (data x hx).2.1, (data x hx).2.2.1⟩)
        (free_wider both free incl (fun x hx => ⟨(data x hx).1,(data x hx).2.2⟩))
      have balance : 2*S.card + t ≤ X := by
        by_cases h3 : r = 3
        · subst r
          simp only [t, if_true]
          omega
        · simp only [t, if_neg h3]
          have hc := Nat.mul_le_mul_right S.card (show 5 ≤ r+1 by omega)
          omega
      have part := (F X).card_filter_add_card_filter_not (fun x => t < x)
      have eq : ((F X).filter fun x => ¬t<x) = F t := by
        ext x
        simp only [F, mem_filter]
        constructor
        · rintro ⟨⟨hxP, _⟩, hxt⟩
          exact ⟨hxP, by omega⟩
        · rintro ⟨hxP, hxt⟩
          exact ⟨⟨hxP, by omega⟩, by omega⟩
      rw [eq] at part
      change S.card + (F t).card = (F X).card at part
      have tail := ih t ht
      omega
  have eq : F D = P := filter_eq_self.mpr within
  simpa only [eq] using inductionBound D

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma two_layers {r N a E K R P B : ℕ} (hr : 1 ≤ r) (layers : 2*a ≤ N)
    (res : r*R ≤ a+E) (duplicates : P ≤ R) (half : 2*P ≤ N-2*a+K)
    (count : B ≤ R+P) : (r+1)*B ≤ N+2*E+K := by
  have single : B ≤ 2*R := by omega
  have more := Nat.mul_le_mul_left (r-1) single
  have ident : r-1+1=r := by omega
  have iB := congrArg (fun j : ℕ => j*B) ident
  have iR := congrArg (fun j : ℕ => j*(2*R)) ident
  have dec := Nat.sub_add_cancel layers
  nlinarith only [more, iB, iR, dec, res, count, half]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma strip_tail {r a N E C : ℕ} {A B : Finset ℕ} (hr : 3 ≤ r) (ha : 0 < a)
    (hain : a ∈ A) (lo : 2*a ≤ N) (hi : N ≤ 3*a) (subA : B ⊆ A)
    (sub : B ⊆ Ioc a N) (free : FullColumns.Free r A)
    (res : r*(B.image (·%a)).card ≤ a+E)
    (wide : ∀ (X : ℕ) (S : Finset ℕ), (∀ x ∈ S, 0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X) →
      FullColumns.Free r S → (r+1)*S.card ≤ X+C) :
    (r+1)*B.card ≤ N+2*E+(24*(C+1)+2) := by
  classical
  let P := FullColumns.complete B a 2
  have completeLift (u : ℕ) (hu : u ∈ P) (k : ℕ) (hk : k ∈ Icc 1 2) :
      k*a+u ∈ B := (mem_filter.mp hu).2 k hk
  have bounds (u : ℕ) (hu : u ∈ P) : u ≤ N-2*a := by
    have := (mem_Ioc.mp (sub (completeLift u hu 2 (by decide)))).2
    omega
  have half := complete_half hr
    (fun u hu k hk => subA (completeLift u hu k hk)) free wide bounds
  have layers (b : ℕ) (hb : b ∈ B) : b / a ∈ Icc 1 2 := by
    have mem := mem_Ioc.mp (sub hb)
    have strict : b < 3*a := by
      by_contra! hbr
      have eq : b = 3*a := by omega
      have dv : a ∣ b := eq ▸ dvd_mul_left _ _
      have hsum : a ∣ ∑ _i : Fin r, b := by
        simpa using dv.trans (dvd_mul_left b r)
      exact free a hain (fun _ => b) (fun _ => subA hb) (fun _ => mem.1) hsum
    refine mem_Icc.mpr ⟨Nat.div_pos mem.1.le ha, ?_⟩
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha).mpr strict)
  have count : B.card ≤ (B.image (·%a)).card + P.card := by
    simpa [P] using FullColumns.card_bound (B := B) (by decide : 0 < 2) layers
  have subR : P ⊆ B.image (·%a) := filter_subset _ _
  exact two_layers (by omega) lo res (card_le_card subR) half count

end ThirdStrip
end
section
namespace OMA.Erdos13Cyclic
open Finset
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma quotient_periods {G : Type} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (hne : S.Nonempty) :
    let H := AddAction.stabilizer G (S : Set G)
    let p := QuotientAddGroup.mk' H
    ∀ (q : G ⧸ H), q ∈ (S.image p).addStab ↔ q = 0 := by
  classical
  intro H p
  have fix (x : G) : x ∈ H ↔ x +ᵥ S = S := by
    change x ∈ AddAction.stabilizer G (S : Set G) ↔ _
    rw [AddAction.mem_stabilizer_iff, ← Finset.coe_vadd_finset, Finset.coe_inj]
  have saturated (z : G) : p z ∈ S.image p ↔ z ∈ S := by
    constructor
    · intro hz
      obtain ⟨y, hy, heq⟩ := mem_image.mp hz
      have hmem : z - y ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp heq.symm
      have hz' := vadd_mem_vadd_finset (a := z - y) hy
      rw [(fix _).mp hmem] at hz'
      simpa [vadd_eq_add] using hz'
    · exact mem_image_of_mem _
  intro q
  rw [Finset.mem_addStab (hne.image _)]
  constructor
  · intro hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    apply (QuotientAddGroup.eq_zero_iff x).mpr
    apply (fix x).mpr
    apply Finset.eq_of_subset_of_card_le _ (by simp)
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.mp hz
    apply (saturated _).mp
    have h := vadd_mem_vadd_finset (a := p x) (mem_image_of_mem p hy)
    rw [hq] at h
    simpa only [vadd_eq_add, map_add] using h
  · rintro rfl
    simp

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem quotient_witness {r a : ℕ} (hr : 2 ≤ r) (ha : 0 < a)
    (T : Finset ℕ) (hT : T.Nonempty)
    (free : ∀ b : Fin r → ℕ, (∀ i, b i ∈ T) → ¬ a ∣ ∑ i, b i) :
    ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ (∀ b ∈ T, ¬ d ∣ b) ∧
      r * (T.image (fun x => x % d)).card ≤ d + r - 2 := by
  classical
  let : NeZero a := ⟨ha.ne'⟩
  let B := T.image (fun x : ℕ => (x : ZMod a))
  let S := r • B
  have hB : B.Nonempty := hT.image _
  have hS : S.Nonempty := hB.nsmul
  have hz : (0 : ZMod a) ∉ S := by
    intro h
    obtain ⟨f, hf⟩ := Finset.mem_nsmul.mp h
    have chooseNat (i : Fin r) : ∃ x ∈ T, (x : ZMod a) = (f i : ZMod a) :=
      mem_image.mp (f i).property
    choose b hb he using chooseNat
    apply free b hb
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sum]
    simpa only [he, List.sum_ofFn] using hf
  let H := AddAction.stabilizer (ZMod a) (S : Set (ZMod a))
  let Q := ZMod a ⧸ H
  let p := QuotientAddGroup.mk' H
  let C := B.image p
  have pmem (x : ZMod a) (hx : x ∈ H) : x +ᵥ S = S := by
    apply Finset.coe_inj.mp
    rw [Finset.coe_vadd_finset]
    exact AddAction.mem_stabilizer_iff.mp hx
  have mapS : S.image p = r • C := Finset.image_nsmul p B r
  have hzQ : (0 : Q) ∉ r • C := by
    rw [← mapS]
    rintro h
    obtain ⟨y, hy, hyp⟩ := mem_image.mp h
    have hneg := pmem (-y) (H.neg_mem ((QuotientAddGroup.eq_zero_iff y).mp hyp))
    have h0 := vadd_mem_vadd_finset (a := -y) hy
    rw [hneg] at h0
    exact hz (by simpa [vadd_eq_add] using h0)
  have per : (r • C).addStab = {0} := by
    ext q
    rw [← mapS, mem_singleton]
    exact quotient_periods S hS q
  have hC : C.Nonempty := hB.image _
  have estimate := Finset.card_nsmul_bound (r := r) (by omega) C hC
  rw [per] at estimate
  have simplified : r * C.card ≤ (r • C).card + (r - 1) := by
    simpa only [card_singleton, Nat.mul_one] using estimate
  let g : Q := p 1
  let d := addOrderOf g
  have gen (n : ℕ) : p (n : ZMod a) = n • g := by
    change p (n : ZMod a) = n • p 1
    rw [← map_nsmul]
    simp [nsmul_eq_mul]
  let : Fintype Q := Fintype.ofFinite _
  have hd : d = Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card]
    apply addOrderOf_eq_card_of_forall_mem_zmultiples
    intro x
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨(z.val : ℤ), ?_⟩
    rw [natCast_zsmul]
    change z.val • g = p z
    rw [← gen, ZMod.natCast_zmod_val]
  have cardIneq := Finset.card_lt_univ_of_notMem hzQ
  have hpos : 0 < d := hd ▸ Fintype.card_pos
  refine ⟨d, hpos, ?_, ?_, ?_⟩
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    simpa using (gen a).symm
  · intro b hb hdvd
    have hzero : p (b : ZMod a) = 0 := (gen b).trans (addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd)
    have hbt : p (b : ZMod a) ∈ C := mem_image_of_mem _ (mem_image_of_mem _ hb)
    rw [hzero] at hbt
    apply hzQ
    simpa using (nsmul_mem_nsmul (n := r) hbt)
  · have conv (n : ℕ) : (n % d) • g = p (n : ZMod a) :=
      (nsmul_eq_nsmul_iff_modEq.mpr (Nat.mod_modEq n d)).trans (gen n).symm
    have imageC : (T.image (fun x => x % d)).image (fun i => i • g) = C := by
      dsimp [C, B]
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun n _ => conv n
    have inj : (↑(T.image (fun x => x % d)) : Set ℕ).InjOn (fun i => i • g) := by
      intro x hx y hy hh
      obtain ⟨m, _, rfl⟩ := mem_image.mp hx
      obtain ⟨n, _, rfl⟩ := mem_image.mp hy
      have modEq := nsmul_eq_nsmul_iff_modEq.mp hh
      change m % d % d = n % d % d at modEq
      simpa only [Nat.mod_mod] using modEq
    have hcard := Finset.card_image_of_injOn inj
    rw [imageC] at hcard
    rw [← hcard]
    omega

end OMA.Erdos13Cyclic
end
section
namespace OMA.Erdos13UpperShell
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem wide_shell_tail {r a d N : ℕ} (hr : 3 ≤ r)
    (cut : 4*r*N ≤ 8*r*a + N)
    (han : a ≤ N) (hd : 16*r < d) (hdvd : d ∣ a) (B : Finset ℕ)
    (hs : B ⊆ Ioc a N) (hres : r * (B.image (fun x => x%d)).card ≤ d + r - 2) :
    (r+1)*B.card ≤ N + 32*r := by
  by_cases half : N ≤ 2*a
  · have bound := upper_shell_tail (by omega) half han hd hdvd B hs hres
    omega
  have eEq : N - 2*a + 2*a = N := by omega
  have eScaled := congrArg (fun n : ℕ => 4*r*n) eEq
  have eBudget : 4*r*(N-2*a) ≤ N := by nlinarith only [eScaled, cut]
  have eLo := Nat.mul_le_mul_right (N-2*a) (show 1 ≤ r by omega)
  have eSimple : 4*(N-2*a) ≤ N := by nlinarith only [eBudget,eLo]
  have lengthBound : 8*(N-a) ≤ 5*N := by omega
  have hpos : 0 < d := by omega
  obtain ⟨h, hh⟩ := hdvd
  let R := B.image (fun x => x%d)
  change r*R.card ≤ d+r-2 at hres
  have hres' : r*R.card ≤ d+r := by omega
  by_cases hsmall : h ≤ 16
  · let P := B.filter fun x => x ≤ 2*a
    let Q := B.filter fun x => ¬ x ≤ 2*a
    have cover : P ⊆ Ioc a (a+h*d) := by
      intro x hx
      have hp := mem_filter.mp hx
      rw [mul_comm h d, ← hh]
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hs hp.1)).1, by omega⟩
    have hp := count_residues_in_blocks hpos cover
    have hIm : (P.image (fun x => x%d)) ⊆ R := image_subset_image (filter_subset _ _)
    have cnt := hp.trans (Nat.mul_le_mul_left h (card_le_card hIm))
    have hc := Nat.mul_le_mul_left r cnt
    have hk := Nat.mul_le_mul_left h hres'
    have hrh := Nat.mul_le_mul_right r hsmall
    have hQ : Q ⊆ Ioc (2*a) N := by
      intro x hx
      have hq := mem_filter.mp hx
      exact mem_Ioc.mpr ⟨lt_of_not_ge hq.2, (mem_Ioc.mp (hs hq.1)).2⟩
    have hQc := card_le_card hQ
    rw [Nat.card_Ioc] at hQc
    have hQr := Nat.mul_le_mul_left r hQc
    have partition : P.card+Q.card = B.card := B.card_filter_add_card_filter_not _
    have hSum := congrArg (fun s : ℕ => r*s) partition
    have h3 := Nat.mul_le_mul_right B.card hr
    have ha2 : 2*a ≤ N := by omega
    nlinarith only [hc, hk, hrh, hh, hQr, hSum, h3, ha2, eBudget, Nat.zero_le r]
  · let q := (N-a)/d
    have hq : q*d ≤ N-a := Nat.div_mul_le_self _ _
    have len : N-a < (q+1)*d := by
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.mod_add_div (N-a) d
      have := Nat.mod_lt (N-a) hpos
      change N-a < (N-a)/d*d + d
      rw [Nat.mul_comm ((N-a)/d) d]
      omega
    have cnt : B.card ≤ (q+1)*R.card := by
      apply count_residues_in_blocks hpos
      intro x hx
      have hb := mem_Ioc.mp (hs hx)
      exact mem_Ioc.mpr ⟨hb.1, by omega⟩
    have hc := Nat.mul_le_mul_left r cnt
    have hk := Nat.mul_le_mul_left (q+1) hres'
    have hqr := Nat.mul_le_mul_left q (show 16*r ≤ d by omega)
    have hdb := Nat.mul_le_mul_left d (show 16 ≤ h by omega)
    have h3 := Nat.mul_le_mul_right B.card hr
    nlinarith only [hc, hk, hqr, hdb, hq, hh, han, lengthBound, h3, Nat.zero_le N, Nat.zero_le r]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem wide_shell_of_quotients {r N : ℕ} (hr : 3 ≤ r) (A : Finset ℕ)
    (sub : ∀ a ∈ A, 0 < a ∧ 4*r*N ≤ 8*r*a + N ∧ a ≤ N)
    (witness : ∀ a ∈ A, (A.filter fun x => a < x).Nonempty →
      ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
        r * ((A.filter fun x => a < x).image (fun x => x % d)).card ≤ d + r - 2) :
    (r+1)*A.card ≤ N + (r+1)*(16*r+1) + 32*r := by
  classical
  have aw (a) (ha : a ∈ A) : ∃ d : ℕ, 0 < d ∧ d ∣ a ∧
      (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
      r * ((A.filter fun x => a < x).image (fun x => x % d)).card ≤ d+r-2 := by
    by_cases ht : (A.filter fun x => a < x).Nonempty
    · exact witness a ha ht
    · rw [not_nonempty_iff_eq_empty] at ht
      refine ⟨a, (sub a ha).1, dvd_refl _, ?_, by simp [ht]⟩
      intro b hb hlt
      have hmem : b ∈ (A.filter fun x => a < x) := mem_filter.mpr ⟨hb, hlt⟩
      simp [ht] at hmem
  choose! f pos div later size using aw
  let E := A.filter fun x => f x ≤ 16*r
  have low : E.card ≤ 16*r := by
    have hc : E.card ≤ (Icc 1 (16*r)).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        have h := mem_filter.mp hx
        exact mem_Icc.mpr ⟨pos x h.1, h.2⟩
      · intro x hx y hy he
        have hxa := (mem_filter.mp hx).1
        have hya := (mem_filter.mp hy).1
        rcases lt_trichotomy x y with h | h | h
        · exact False.elim (later x hxa y hya h (he ▸ div y hya))
        · exact h
        · exact False.elim (later y hya x hxa h (he ▸ div x hxa))
    simpa using hc
  let G := A.filter fun x => 16*r < f x
  by_cases non : G.Nonempty
  · let a := G.min' non
    have hag : a ∈ G := min'_mem _ _
    have hf := mem_filter.mp hag
    let B := A.filter fun x => a < x
    have hB : B ⊆ Ioc a N := by
      intro x hx
      have hx' := mem_filter.mp hx
      exact mem_Ioc.mpr ⟨hx'.2, (sub x hx'.1).2.2⟩
    have ht := wide_shell_tail hr (sub a hf.1).2.1 (sub a hf.1).2.2 hf.2
      (div a hf.1) B hB (size a hf.1)
    have cover : A ⊆ E ∪ insert a B := by
      intro x hx
      by_cases h : f x ≤ 16*r
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
      · have hxg : x ∈ G := mem_filter.mpr ⟨hx, by omega⟩
        have hax : a ≤ x := min'_le _ _ hxg
        by_cases eq : x = a
        · exact mem_union_right _ (mem_insert.mpr (Or.inl eq))
        · exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hx, by omega⟩)))
    have cnt := (card_le_card cover).trans (card_union_le _ _)
    have ins := card_insert_le a B
    have hcard : A.card ≤ 16*r+1+B.card := by omega
    have := Nat.mul_le_mul_left (r+1) hcard
    nlinarith only [this, ht]
  · have cover : A ⊆ E := by
      intro x hx
      apply mem_filter.mpr
      refine ⟨hx, ?_⟩
      by_contra! h
      exact non ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
    have hc := Nat.mul_le_mul_left (r+1) ((card_le_card cover).trans low)
    nlinarith only [hc, Nat.zero_le N, Nat.zero_le r]

end OMA.Erdos13UpperShell
end
section
namespace OMA.Erdos13Cyclic
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem witness_of_free {r : ℕ} (hr : 2 ≤ r) {A : Finset ℕ} (free : FullColumns.Free r A)
    (pos : ∀ a ∈ A, 0 < a) (a : ℕ) (ha : a ∈ A)
    (hne : (A.filter fun x => a < x).Nonempty) :
    ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
        r * ((A.filter fun x => a < x).image (fun x => x % d)).card ≤ d + r - 2 := by
  obtain ⟨d, hd, hdvd, hno, hsize⟩ := quotient_witness hr (pos a ha) _ hne
    (fun b hb => free a ha b (fun i => (mem_filter.mp (hb i)).1) (fun i => (mem_filter.mp (hb i)).2))
  exact ⟨d, hd, hdvd, fun b hb hlt => hno b (mem_filter.mpr ⟨hb,hlt⟩), hsize⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem count_residue_fibers (B : Finset ℕ) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hdvd : d ∣ a) :
    (B.image (fun x => x % a)).card ≤ (a / d) * (B.image (fun x => x % d)).card := by
  classical
  let R := B.image (fun x => x % a)
  let T := B.image (fun x => x % d)
  have bound : R.card ≤ ((range (a / d)) ×ˢ T).card := by
    apply card_le_card_of_injOn (fun x => (x / d, x % d))
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      refine mem_product.mpr ⟨mem_range.mpr ?_, ?_⟩
      · apply (Nat.div_lt_iff_lt_mul hd).mpr
        rw [Nat.div_mul_cancel hdvd]
        exact Nat.mod_lt _ ha
      · change y % a % d ∈ T
        rw [Nat.mod_mod_of_dvd _ hdvd]
        exact mem_image_of_mem _ hy
    · intro x hx y hy hp
      have h1 : x / d = y / d := congrArg Prod.fst hp
      have h2 : x % d = y % d := congrArg Prod.snd hp
      have eq := Nat.mod_add_div x d
      rwa [h1, h2, Nat.mod_add_div, eq_comm] at eq
  simpa [card_product] using bound

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem residue_bound_of_quotient (B : Finset ℕ) {r a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hdvd : d ∣ a) (hres : r * (B.image (fun x => x % d)).card ≤ d + r - 2) :
    r * (B.image (fun x => x % a)).card ≤ a + (a / d) * r := by
  have basic := count_residue_fibers B ha hd hdvd
  calc r * (B.image (fun x => x % a)).card ≤ r * ((a/d) * (B.image (fun x => x % d)).card) :=
         Nat.mul_le_mul_left _ basic
       _ = (a/d) * (r * (B.image (fun x => x % d)).card) := by ring
       _ ≤ (a/d) * (d+r) := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by rw [Nat.mul_add, Nat.div_mul_cancel hdvd]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem wide_shell {r N : ℕ} (hr : 3 ≤ r) (A : Finset ℕ)
    (sub : ∀ a ∈ A, 0 < a ∧ 4*r*N ≤ 8*r*a + N ∧ a ≤ N) (free : FullColumns.Free r A) :
    (r+1)*A.card ≤ N + (r+1)*(16*r+1) + 32*r :=
  OMA.Erdos13UpperShell.wide_shell_of_quotients hr A sub
    (witness_of_free (by omega) free (fun a ha => (sub a ha).1))

end OMA.Erdos13Cyclic
end
section
namespace OMA.Erdos13UpperShell
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma third_large_stabilizer {r a d N : ℕ} (hr : 3 ≤ r) (ha : N ≤ 3*a)
    (han : a ≤ N) (hd : 64*r < d) (large : 64 < a/d)
    (B : Finset ℕ) (hs : B ⊆ Ioc a N)
    (hres : r * (B.image (fun x => x%d)).card ≤ d + r - 2) :
    (r+1)*B.card ≤ N + 32*r := by
  have hpos : 0 < d := by omega
  have hD := (Nat.mul_le_mul_right d (show 64 ≤ a/d by omega)).trans (Nat.div_mul_le_self _ _)
  let R := B.image (fun x => x%d)
  change r*R.card ≤ d+r-2 at hres
  have hres' : r*R.card ≤ d+r := by omega
  have lengthBound : 3*(N-a) ≤ 2*N := by omega
  let q := (N-a)/d
  have hq : q*d ≤ N-a := Nat.div_mul_le_self _ _
  have len : N-a < (q+1)*d := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.mod_add_div (N-a) d
    have := Nat.mod_lt (N-a) hpos
    change N-a < (N-a)/d*d + d
    rw [Nat.mul_comm ((N-a)/d) d]
    omega
  have cnt : B.card ≤ (q+1)*R.card := by
    apply count_residues_in_blocks hpos
    intro x hx
    have hb := mem_Ioc.mp (hs hx)
    exact mem_Ioc.mpr ⟨hb.1, by omega⟩
  have hc := Nat.mul_le_mul_left r cnt
  have hk := Nat.mul_le_mul_left (q+1) hres'
  have hqr := Nat.mul_le_mul_left q (show 64*r ≤ d by omega)
  have h3 := Nat.mul_le_mul_right B.card hr
  nlinarith only [hc, hk, hqr, hD, hq, han, lengthBound, h3, Nat.zero_le N, Nat.zero_le r]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma select_large_quotient {r N L K : ℕ} (A : Finset ℕ)
    (positive : ∀ a ∈ A, 0 < a)
    (witness : ∀ a ∈ A, (A.filter fun x => a < x).Nonempty →
      ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
        r * ((A.filter fun x => a < x).image (fun x => x % d)).card ≤ d + r - 2)
    (tail : ∀ a ∈ A, ∀ d : ℕ, L < d → d ∣ a →
      r * ((A.filter fun x => a < x).image (fun x => x % d)).card ≤ d+r-2 →
      (r+1)*(A.filter fun x => a<x).card ≤ N+K) :
    (r+1)*A.card ≤ N + K + (r+1)*(L+1) := by
  classical
  have aw (a) (ha : a ∈ A) : ∃ d : ℕ, 0 < d ∧ d ∣ a ∧
      (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
      r * ((A.filter fun x => a < x).image (fun x => x % d)).card ≤ d+r-2 := by
    by_cases ht : (A.filter fun x => a < x).Nonempty
    · exact witness a ha ht
    · rw [not_nonempty_iff_eq_empty] at ht
      refine ⟨a, positive a ha, dvd_refl _, ?_, by simp [ht]⟩
      intro b hb hlt
      have hmem : b ∈ (A.filter fun x => a < x) := mem_filter.mpr ⟨hb, hlt⟩
      simp [ht] at hmem
  choose! f pos div later size using aw
  let E := A.filter fun x => f x ≤ L
  have low : E.card ≤ L := by
    have hc : E.card ≤ (Icc 1 (L)).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        have h := mem_filter.mp hx
        exact mem_Icc.mpr ⟨pos x h.1, h.2⟩
      · intro x hx y hy he
        have hxa := (mem_filter.mp hx).1
        have hya := (mem_filter.mp hy).1
        rcases lt_trichotomy x y with h | h | h
        · exact False.elim (later x hxa y hya h (he ▸ div y hya))
        · exact h
        · exact False.elim (later y hya x hxa h (he ▸ div x hxa))
    simpa using hc
  let G := A.filter fun x => L < f x
  by_cases non : G.Nonempty
  · let a := G.min' non
    have hag : a ∈ G := min'_mem _ _
    have hf := mem_filter.mp hag
    let B := A.filter fun x => a < x
    have ht : (r+1)*B.card ≤ N+K := tail a hf.1 (f a) hf.2 (div a hf.1) (size a hf.1)
    have cover : A ⊆ E ∪ insert a B := by
      intro x hx
      by_cases h : f x ≤ L
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
      · have hxg : x ∈ G := mem_filter.mpr ⟨hx, by omega⟩
        have hax : a ≤ x := min'_le _ _ hxg
        by_cases eq : x = a
        · exact mem_union_right _ (mem_insert.mpr (Or.inl eq))
        · exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hx, by omega⟩)))
    have cnt := (card_le_card cover).trans (card_union_le _ _)
    have ins := card_insert_le a B
    have hcard : A.card ≤ L+1+B.card := by omega
    have := Nat.mul_le_mul_left (r+1) hcard
    nlinarith only [this, ht]
  · have cover : A ⊆ E := by
      intro x hx
      apply mem_filter.mpr
      refine ⟨hx, ?_⟩
      by_contra! h
      exact non ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
    have hc := Nat.mul_le_mul_left (r+1) ((card_le_card cover).trans low)
    nlinarith only [hc, Nat.zero_le N, Nat.zero_le r, Nat.zero_le K]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem bound_on_third_shell {r N : ℕ} (hr : 3 ≤ r) (A : Finset ℕ)
    (sub : ∀ a ∈ A, 0 < a ∧ N ≤ 3*a ∧ a ≤ N) (free : Free r A) :
    (r+1)*A.card ≤ N + (128*r + 24*((r+1)*(16*r+1)+32*r+1)+2) + (r+1)*(64*r+1) := by
  classical
  have pos (a) (ha : a ∈ A) := (sub a ha).1
  apply select_large_quotient A pos (OMA.Erdos13Cyclic.witness_of_free (by omega) free pos)
  intro a hain d hd hdvd hres
  let B := A.filter fun x => a < x
  change (r+1)*B.card ≤ _
  have hB : B ⊆ Ioc a N := by
    intro x hx
    have hf := mem_filter.mp hx
    exact mem_Ioc.mpr ⟨hf.2,(sub x hf.1).2.2⟩
  have apos := pos a hain
  have ha := (sub a hain).2.1
  have han := (sub a hain).2.2
  by_cases upper : N ≤ 2*a
  · have := upper_shell_tail (by omega : 2≤r) upper han (by omega : 16*r<d) hdvd B hB hres
    omega
  by_cases large : 64 < a/d
  · have := third_large_stabilizer hr ha han hd large B hB hres
    omega
  · have reduced := OMA.Erdos13Cyclic.residue_bound_of_quotient B apos (by omega : 0<d) hdvd hres
    have hR := reduced.trans (Nat.add_le_add_left (Nat.mul_le_mul_right r (show a/d≤64 by omega)) a)
    have w (X : ℕ) (S : Finset ℕ)
        (hs : ∀ x ∈ S, 0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X) (hf : Free r S) :
        (r+1)*S.card ≤ X+((r+1)*(16*r+1)+32*r) := by
      simpa only [Nat.add_assoc] using OMA.Erdos13Cyclic.wide_shell hr S hs hf
    have hb := ThirdStrip.strip_tail hr apos hain (by omega : 2*a ≤ N) ha
      (show B ⊆ A by exact filter_subset _ _) hB free hR w
    omega

end OMA.Erdos13UpperShell
end
section
namespace Erdos13ReducedProgression
open Finset OMA.Erdos13UpperShell
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma progression_numeric {r d a N L q t s c b : ℕ}
    (hr : 3 ≤ r) (hd : 2 ≤ d) (hq : r+2 ≤ q)
    (available : a+d*L ≤ N) (base : q ≤ a) (periods : t*q+s = L)
    (res : r*c ≤ q+r-2) (cap : b ≤ t*c+min s c) :
    (r+d)*b ≤ N+r-2 := by
  have capacity : r*c ≤ q+(r-2) := by omega
  have two : 2*c+(r-2) ≤ q := by
    by_cases hc : c ≤ 2
    · omega
    have h := Nat.mul_le_mul_right (r-2) (show 3 ≤ c by omega)
    have hr₀ : r-2+2 = r := by omega
    have id := congrArg (fun x => x*c) hr₀
    nlinarith only [capacity,h,id]
  have gap : c ≤ q := by omega
  have gap2 := Nat.mul_le_mul_right (q-c) hd
  have subtract := Nat.sub_add_cancel gap
  have pay : q+(r-2) ≤ d*(q-c) := by omega
  have hcount : b + t*(q-c) ≤ L := by
    have z := congrArg (fun x : ℕ => t*x) subtract
    have ms := min_le_left s c
    nlinarith only [cap,periods,z,ms]
  have hprice := Nat.mul_le_mul_left (t+1) capacity
  have hinc := Nat.mul_le_mul_left r (show b ≤ (t+1)*c by
    have := min_le_right s c
    rw [Nat.add_mul]
    omega)
  have charge := Nat.mul_le_mul_left t pay
  have uses := Nat.mul_le_mul_left d hcount
  have dec : r-2+2=r := by omega
  have bound : (r+d)*b + 2 ≤ N+r := by
    nlinarith only [hinc,hprice,charge,uses,available,base,dec]
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma progression_tail {r d a N q : ℕ}
    (hr : 3 ≤ r) (hd : 2 ≤ d) (hq : r+2 ≤ q)
    (qa : q ∣ a) (ha : 0 < a) (han : a ≤ N) (cop : a.Coprime d)
    (B : Finset ℕ) (sub : B ⊆ Ioc a N) (cong : ∀ b ∈ B, b ≡ a [MOD d])
    (quot : r*(B.image (·%q)).card ≤ q+r-2) : (r+d)*B.card ≤ N+r-2 := by
  classical
  let L := (N-a)/d
  let T := (Icc 1 L).filter (fun j => a+d*j ∈ B)
  have rep (b : ℕ) (hb : b ∈ B) : a + d*((b-a)/d) = b := by
    have hx := mem_Ioc.mp (sub hb)
    have dv : d ∣ b-a := (Nat.modEq_iff_dvd' hx.1.le).mp (cong b hb).symm
    rw [Nat.mul_div_cancel' dv]
    omega
  have hc : B.card ≤ T.card := by
    apply card_le_card_of_injOn (fun x => (x-a)/d)
    · intro x hx
      have hi := mem_Ioc.mp (sub hx)
      have eqx := rep x hx
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,Nat.div_le_div_right (Nat.sub_le_sub_right hi.2 a)⟩,?_⟩
      · change 1 ≤ (x-a)/d
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz, Nat.mul_zero, Nat.add_zero] at eqx
        omega
      · change a + d * ((x-a)/d) ∈ B
        rwa [eqx]
    · intro x hx y hy he
      have ex := rep x hx
      simpa only [he,rep y hy] using ex.symm
  let R := T.image (·%q)
  have image : R.card ≤ (B.image (·%q)).card := by
    apply card_le_card_of_injOn (fun j => (a+d*j)%q)
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have eqmod : a+d*(j%q) ≡ a+d*j [MOD q] := ((Nat.mod_modEq j q).mul_left d).add_left a
      change (a+d*(j%q))%q ∈ _
      rw [show (a+d*(j%q))%q=(a+d*j)%q from eqmod]
      exact mem_image_of_mem _ (mem_filter.mp hj).2
    · intro x hx y hy he
      have eqmod : a+d*x ≡ a+d*y [MOD q] := he
      have same := Nat.ModEq.cancel_left_of_coprime (cop.of_dvd_left qa) (eqmod.add_left_cancel' a)
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      obtain ⟨k,_,rfl⟩ := mem_image.mp hy
      simpa [Nat.ModEq] using same
  have res := (Nat.mul_le_mul_left r image).trans quot
  have periods : L/q*q+L%q=L := by simpa only [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div L q
  have cap := Erdos13HalfOccupied.count_by_period q (L/q) (L%q) (Nat.mod_lt _ (by omega)).le R 1 T
    (by
      rw [periods]
      intro x hx
      have h := mem_Icc.mp (mem_filter.mp hx).1
      exact mem_Ico.mpr ⟨h.1,by omega⟩)
    (fun j hj => mem_image_of_mem _ hj)
  have available := Nat.mul_div_le (N-a) d
  exact progression_numeric hr hd hq (by dsimp [L]; omega) (Nat.le_of_dvd ha qa) periods res (hc.trans cap)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem reduced_progression_bound {r d c N : ℕ} (hr : 3 ≤ r) (hd : 2 ≤ d) (cop : c.Coprime d)
    (A : Finset ℕ) (within : A ⊆ Icc 1 N) (cong : ∀ a ∈ A, a ≡ c [MOD d])
    (free : FullColumns.Free r A) : A.card ≤ N/(r+d)+r+3 := by
  have pos (a) (ha : a ∈ A) := (mem_Icc.mp (within ha)).1
  have h := select_large_quotient (r := r) (N := (r+1)*(N/(r+d)+1)) (L := r+1) (K := 0)
    A pos (OMA.Erdos13Cyclic.witness_of_free (by omega) free pos) (by
      intro a ha q hq qa quot
      let B := A.filter (a < ·)
      have hB : B ⊆ Ioc a N := by
        intro x hx
        have h := mem_filter.mp hx
        exact mem_Ioc.mpr ⟨h.2,(mem_Icc.mp (within h.1)).2⟩
      have acop : a.Coprime d := by
        rw [Nat.coprime_iff_gcd_eq_one,(cong a ha).gcd_eq]
        exact cop
      have tail := progression_tail hr hd (by omega) qa (pos a ha) (mem_Icc.mp (within ha)).2 acop
        B hB (fun x hx => (cong x (mem_filter.mp hx).1).trans (cong a ha).symm) quot
      have bt : B.card ≤ N/(r+d)+1 := by
        by_contra! hh
        have t := Nat.mul_le_mul_left (r+d) (show N/(r+d)+2 ≤ B.card by omega)
        have rem := Nat.mod_add_div N (r+d)
        have hl := Nat.mod_lt N (show 0< r+d by omega)
        have linear : (r+d)*B.card ≤ N+r := by omega
        nlinarith only [t,linear,rem,hl,hd]
      simpa using Nat.mul_le_mul_left (r+1) bt)
  have final : (r+1)*A.card ≤ (r+1)*(N/(r+d)+r+3) := by
    convert h using 1
    ring
  exact Nat.le_of_mul_le_mul_left final (by omega)

end Erdos13ReducedProgression
end
section
namespace OMA.Erdos13UpperShell
open Finset FullColumns ThirdStrip
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma complete_strict {r a C D : ℕ} (hr : 3 ≤ r) {A P : Finset ℕ}
    (both : ∀ u ∈ P, ∀ k ∈ Icc 1 2, k*a+u ∈ A) (free : Free r A)
    (wide : ∀ (X : ℕ) (S : Finset ℕ), (∀ x ∈ S, 0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X) →
      Free r S → (r+1)*S.card ≤ X+C)
    (within : ∀ u ∈ P, u ≤ D) :
    25*P.card ≤ 12*D + 25*(100*(C+1)+1) := by
  classical
  let F (t : ℕ) := P.filter fun u => u ≤ t
  have inductionBound (X : ℕ) : 25*(F X).card ≤ 12*X + 25*(100*(C+1)+1) := by
    induction X using Nat.strong_induction_on with
    | h X ih =>
      by_cases small : X ≤ 100*(C+1)
      · have incl : F X ⊆ range (X+1) := by
          intro x hx
          exact mem_range.mpr (by have hh := (mem_filter.mp hx).2; omega)
        have cc := card_le_card incl
        rw [card_range] at cc
        omega
      let t := if r = 3 then 11*X/24 else X/2
      have ht : t < X := by dsimp [t]; split_ifs <;> omega
      let S := (F X).filter fun x => t < x
      have data (x : ℕ) (hx : x ∈ S) :
          0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X ∧ r*X < (2*r+1)*x := by
        obtain ⟨hFx, htx⟩ := mem_filter.mp hx
        have hxX := (mem_filter.mp hFx).2
        by_cases h3 : r = 3
        · subst r
          simp only [t, if_true] at htx
          constructor
          · omega
          constructor
          · omega
          constructor
          · exact hxX
          · omega
        · simp only [t, if_neg h3] at htx
          have hX : X ≤ 2*x := by omega
          have hh := Nat.mul_le_mul_left r hX
          have hxpos : 0 < x := by omega
          exact ⟨hxpos, by nlinarith only [hh, Nat.zero_le X], hxX, by nlinarith only [hh, hxpos]⟩
      have incl : S ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
      have count := wide X S (fun x hx => ⟨(data x hx).1, (data x hx).2.1, (data x hx).2.2.1⟩)
        (free_wider both free incl (fun x hx => ⟨(data x hx).1,(data x hx).2.2⟩))
      have balance : 25*S.card + 12*t ≤ 12*X := by
        by_cases h3 : r = 3
        · subst r
          simp only [t, if_true]
          omega
        · simp only [t, if_neg h3]
          have hc := Nat.mul_le_mul_right S.card (show 5 ≤ r+1 by omega)
          omega
      have part := (F X).card_filter_add_card_filter_not (fun x => t < x)
      have eq : ((F X).filter fun x => ¬t<x) = F t := by
        ext x
        simp only [F, mem_filter]
        constructor
        · rintro ⟨⟨hxP, _⟩, hxt⟩
          exact ⟨hxP, by omega⟩
        · rintro ⟨hxP, hxt⟩
          exact ⟨⟨hxP, by omega⟩, by omega⟩
      rw [eq] at part
      change S.card + (F t).card = (F X).card at part
      have tail := ih t ht
      omega
  have eq : F D = P := filter_eq_self.mpr within
  simpa only [eq] using inductionBound D

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma strip_strict_tail {r a N E C : ℕ} {A B : Finset ℕ} (hr : 3 ≤ r) (ha : 0 < a)
    (hain : a ∈ A) (lo : 2*a ≤ N) (hi : N ≤ 3*a) (subA : B ⊆ A)
    (sub : B ⊆ Ioc a N) (free : FullColumns.Free r A)
    (res : r*(B.image (·%a)).card ≤ a+E)
    (wide : ∀ (X : ℕ) (S : Finset ℕ), (∀ x ∈ S, 0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X) →
      FullColumns.Free r S → (r+1)*S.card ≤ X+C) :
    (24*(r+1)+1)*B.card ≤ 24*N+48*E+2*(25*(100*(C+1)+1)) := by
  classical
  let P := FullColumns.complete B a 2
  have completeLift (u : ℕ) (hu : u ∈ P) (k : ℕ) (hk : k ∈ Icc 1 2) :
      k*a+u ∈ B := (mem_filter.mp hu).2 k hk
  have bounds (u : ℕ) (hu : u ∈ P) : u ≤ N-2*a := by
    have := (mem_Ioc.mp (sub (completeLift u hu 2 (by decide)))).2
    omega
  have half := complete_strict hr
    (fun u hu k hk => subA (completeLift u hu k hk)) free wide bounds
  have layers (b : ℕ) (hb : b ∈ B) : b / a ∈ Icc 1 2 := by
    have mem := mem_Ioc.mp (sub hb)
    have strict : b < 3*a := by
      by_contra! hbr
      have eq : b = 3*a := by omega
      have dv : a ∣ b := eq ▸ dvd_mul_left _ _
      have hsum : a ∣ ∑ _i : Fin r, b := by
        simpa using dv.trans (dvd_mul_left b r)
      exact free a hain (fun _ => b) (fun _ => subA hb) (fun _ => mem.1) hsum
    refine mem_Icc.mpr ⟨Nat.div_pos mem.1.le ha, ?_⟩
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha).mpr strict)
  have count : B.card ≤ (B.image (·%a)).card + P.card := by
    simpa [P] using FullColumns.card_bound (B := B) (by decide : 0 < 2) layers
  have subR : P ⊆ B.image (·%a) := filter_subset _ _
  have single : B.card ≤ 2*(B.image (·%a)).card := by have := card_le_card subR; omega
  have enough : 25 ≤ 24*r := by omega
  have weighted := Nat.mul_le_mul_left (24*r-25) single
  have eq := Nat.sub_add_cancel enough
  have eqB := congrArg (fun n : ℕ => n*B.card) eq
  have eqR := congrArg (fun n : ℕ => n*(B.image (·%a)).card) eq
  have dec := Nat.sub_add_cancel lo
  nlinarith only [res, half, count, weighted, eqB, eqR, dec]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma third_large_strict {r a d N : ℕ} (hr : 3 ≤ r) (ha : N ≤ 3*a)
    (han : a ≤ N) (hd : 64*r < d) (large : 64 < a/d)
    (B : Finset ℕ) (hs : B ⊆ Ioc a N)
    (hres : r * (B.image (fun x => x%d)).card ≤ d + r - 2) :
    (24*(r+1)+1)*B.card ≤ 24*N+100*r := by
  have hpos : 0 < d := by omega
  have hD := (Nat.mul_le_mul_right d (show 64 ≤ a/d by omega)).trans (Nat.div_mul_le_self _ _)
  let R := B.image (fun x => x%d)
  change r*R.card ≤ d+r-2 at hres
  have hres' : r*R.card ≤ d+r := by omega
  have lengthBound : 3*(N-a) ≤ 2*N := by omega
  let q := (N-a)/d
  have hq : q*d ≤ N-a := Nat.div_mul_le_self _ _
  have len : N-a < (q+1)*d := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.mod_add_div (N-a) d
    have := Nat.mod_lt (N-a) hpos
    change N-a < (N-a)/d*d + d
    rw [Nat.mul_comm ((N-a)/d) d]
    omega
  have cnt : B.card ≤ (q+1)*R.card := by
    apply count_residues_in_blocks hpos
    intro x hx
    have hb := mem_Ioc.mp (hs hx)
    exact mem_Ioc.mpr ⟨hb.1, by omega⟩
  have hc := Nat.mul_le_mul_left r cnt
  have hk := Nat.mul_le_mul_left (q+1) hres'
  have hqr := Nat.mul_le_mul_left q (show 64*r ≤ d by omega)
  have h3 := Nat.mul_le_mul_right B.card hr
  nlinarith only [hc, hk, hqr, hD, hq, han, lengthBound, h3, Nat.zero_le N, Nat.zero_le r]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma select_large_scaled {r t N L K : ℕ} (A : Finset ℕ)
    (positive : ∀ a ∈ A, 0 < a)
    (witness : ∀ a ∈ A, (A.filter fun x => a < x).Nonempty →
      ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
        r * ((A.filter fun x => a < x).image (fun x => x % d)).card ≤ d + r - 2)
    (tail : ∀ a ∈ A, ∀ d : ℕ, L < d → d ∣ a →
      r * ((A.filter fun x => a < x).image (fun x => x % d)).card ≤ d+r-2 →
      t*(A.filter fun x => a<x).card ≤ N+K) :
    t*A.card ≤ N + K + t*(L+1) := by
  classical
  have aw (a) (ha : a ∈ A) : ∃ d : ℕ, 0 < d ∧ d ∣ a ∧
      (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
      r * ((A.filter fun x => a < x).image (fun x => x % d)).card ≤ d+r-2 := by
    by_cases ht : (A.filter fun x => a < x).Nonempty
    · exact witness a ha ht
    · rw [not_nonempty_iff_eq_empty] at ht
      refine ⟨a, positive a ha, dvd_refl _, ?_, by simp [ht]⟩
      intro b hb hlt
      have hmem : b ∈ (A.filter fun x => a < x) := mem_filter.mpr ⟨hb, hlt⟩
      simp [ht] at hmem
  choose! f pos div later size using aw
  let E := A.filter fun x => f x ≤ L
  have low : E.card ≤ L := by
    have hc : E.card ≤ (Icc 1 (L)).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        have h := mem_filter.mp hx
        exact mem_Icc.mpr ⟨pos x h.1, h.2⟩
      · intro x hx y hy he
        have hxa := (mem_filter.mp hx).1
        have hya := (mem_filter.mp hy).1
        rcases lt_trichotomy x y with h | h | h
        · exact False.elim (later x hxa y hya h (he ▸ div y hya))
        · exact h
        · exact False.elim (later y hya x hxa h (he ▸ div x hxa))
    simpa using hc
  let G := A.filter fun x => L < f x
  by_cases non : G.Nonempty
  · let a := G.min' non
    have hag : a ∈ G := min'_mem _ _
    have hf := mem_filter.mp hag
    let B := A.filter fun x => a < x
    have ht : t*B.card ≤ N+K := tail a hf.1 (f a) hf.2 (div a hf.1) (size a hf.1)
    have cover : A ⊆ E ∪ insert a B := by
      intro x hx
      by_cases h : f x ≤ L
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
      · have hxg : x ∈ G := mem_filter.mpr ⟨hx, by omega⟩
        have hax : a ≤ x := min'_le _ _ hxg
        by_cases eq : x = a
        · exact mem_union_right _ (mem_insert.mpr (Or.inl eq))
        · exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hx, by omega⟩)))
    have cnt := (card_le_card cover).trans (card_union_le _ _)
    have ins := card_insert_le a B
    have hcard : A.card ≤ L+1+B.card := by omega
    have := Nat.mul_le_mul_left (r+1) hcard
    nlinarith only [this, ht]
  · have cover : A ⊆ E := by
      intro x hx
      apply mem_filter.mpr
      refine ⟨hx, ?_⟩
      by_contra! h
      exact non ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
    have hc := Nat.mul_le_mul_left (r+1) ((card_le_card cover).trans low)
    nlinarith only [hc, Nat.zero_le N, Nat.zero_le r, Nat.zero_le K]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma sparse_upper_strict {r m a E : ℕ} (hr : 3 ≤ r) (A B : Finset ℕ)
    (subA : B ⊆ A) (sub : B ⊆ Ioc a ((r+1)*m))
    (sparse : 2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m)
    (num : r*B.card ≤ a+E) :
    (24*(r+1)+1)*B.card ≤ 24*((r+1)*m)+25*E := by
  classical
  let T := Ioc (r*m) ((r+1)*m) ∩ A
  change 2*T.card ≤ m at sparse
  by_cases low : a ≤ r*m
  · have incl : B ⊆ Ioc a (r*m) ∪ T := by
      intro x hx
      have hx' := mem_Ioc.mp (sub hx)
      by_cases h : x ≤ r*m
      · exact mem_union_left _ (mem_Ioc.mpr ⟨hx'.1,h⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_Ioc.mpr ⟨by omega,hx'.2⟩,subA hx⟩)
    have bound := (card_le_card incl).trans (card_union_le _ _)
    rw [Nat.card_Ioc] at bound
    have delta := Nat.sub_add_cancel low
    have cap : (r+1)*B.card ≤ (r+1)*(m+E) := by
      nlinarith only [bound, delta, sparse, num, Nat.zero_le m, Nat.zero_le (r*E)]
    have sml : B.card ≤ m+E := Nat.le_of_mul_le_mul_left cap (by omega)
    nlinarith only [bound, delta, sparse, num, sml, Nat.zero_le m]
  · have incl : B ⊆ T := by
      intro x hx
      have hx' := mem_Ioc.mp (sub hx)
      exact mem_inter.mpr ⟨mem_Ioc.mpr ⟨by omega,hx'.2⟩,subA hx⟩
    have hB : 2*B.card ≤ m := (Nat.mul_le_mul_left 2 (card_le_card incl)).trans sparse
    have mul := Nat.mul_le_mul_left r hB
    nlinarith only [hB, mul, Nat.zero_le m, Nat.zero_le E]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem stability_third {r m : ℕ} (hr : 3 ≤ r) (A : Finset ℕ)
    (sub : ∀ a ∈ A, 0 < a ∧ (r+1)*m ≤ 3*a ∧ a ≤ (r+1)*m)
    (free : Free r A) (sparse : 2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m) :
    (24*(r+1)+1)*A.card ≤ 24*((r+1)*m) +
      (3072*r + 2*(25*(100*((r+1)*(16*r+1)+32*r+1)+1))) +
      (24*(r+1)+1)*(64*r+1) := by
  classical
  let N := (r+1)*m
  have pos (a) (ha : a ∈ A) := (sub a ha).1
  apply select_large_scaled A pos (OMA.Erdos13Cyclic.witness_of_free (by omega) free pos)
  intro a hain d hd hdvd hres
  let B := A.filter fun x => a < x
  change (24*(r+1)+1)*B.card ≤ 24*N+_
  have hBA : B ⊆ A := filter_subset _ _
  have hB : B ⊆ Ioc a N := by
    intro x hx
    have hf := mem_filter.mp hx
    exact mem_Ioc.mpr ⟨hf.2,(sub x hf.1).2.2⟩
  have apos := pos a hain
  have ha : N ≤ 3*a := (sub a hain).2.1
  have han : a ≤ N := (sub a hain).2.2
  by_cases large : 64 < a/d
  · have := third_large_strict hr ha han hd large B hB hres
    omega
  have reduced := OMA.Erdos13Cyclic.residue_bound_of_quotient B apos (by omega : 0<d) hdvd hres
  have hR := reduced.trans (Nat.add_le_add_left (Nat.mul_le_mul_right r (show a/d≤64 by omega)) a)
  by_cases upper : N ≤ 2*a
  · have cnt : B.card ≤ (B.image (fun x => x%a)).card := by
      have hI : B ⊆ Ioc a (a+1*a) := by
        intro x hx
        have hx' := mem_Ioc.mp (hB hx)
        exact mem_Ioc.mpr ⟨hx'.1, by omega⟩
      simpa only [Nat.one_mul] using count_residues_in_blocks apos hI
    have h := sparse_upper_strict hr A B hBA hB sparse ((Nat.mul_le_mul_left r cnt).trans hR)
    change (24*(r+1)+1)*B.card ≤ 24*N+25*(64*r) at h
    omega
  · have w (X : ℕ) (S : Finset ℕ)
        (hs : ∀ x ∈ S, 0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X) (hf : Free r S) :
        (r+1)*S.card ≤ X+((r+1)*(16*r+1)+32*r) := by
      simpa only [Nat.add_assoc] using OMA.Erdos13Cyclic.wide_shell hr S hs hf
    have h := strip_strict_tail hr apos hain (by omega : 2*a ≤ N) ha hBA hB free hR w
    convert h using 1 <;> ring

end OMA.Erdos13UpperShell
end
section
namespace OMA.Erdos13ManyLayers
open Finset FullColumns
def Shell (r J C : ℕ) : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), (∀ a ∈ A, 0 < a ∧ N ≤ J*a ∧ a ≤ N) →
    Free r A → (r+1)*A.card ≤ N+C

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma gap_factor {r J : ℕ} (hJ : 3 ≤ J) (hr : J < r) :
    J*J + (r+1) + 1 ≤ J*(r+1) := by
  have hr' : r-(J+1)+(J+1)=r := by omega
  have hJ' : J-1+1=J := by omega
  have h := congrArg (fun z : ℕ => J*z) hr'
  have h' := congrArg (fun z : ℕ => z*(r-(J+1))) hJ'
  nlinarith only [hJ, hr', h, h', Nat.zero_le ((J-1)*(r-(J+1)))]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma pay_shell {r J X C t b : ℕ} (hJ : 3 ≤ J) (hr : J < r)
    (cap : (r+1)*b ≤ X+C) (round : J*t ≤ X) (big : J*J*C ≤ X) :
    J*b+t ≤ X := by
  have hcap := Nat.mul_le_mul_left (J*J) cap
  have hround := Nat.mul_le_mul_left (r+1) round
  have factor := Nat.mul_le_mul_right X (gap_factor hJ hr)
  have hcombine : J*(r+1)*(J*b+t) ≤ J*(r+1)*X := by
    nlinarith only [hcap, hround, factor, big]
  exact Nat.le_of_mul_le_mul_left hcombine (by positivity)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma complete_bound {r a J C D : ℕ} (hJ : 3 ≤ J) (hr : J < r) {A P : Finset ℕ}
    (allLifts : ∀ u ∈ P, ∀ k ∈ Icc 1 J, k*a+u ∈ A) (free : Free r A)
    (prev : Shell r J C) (within : ∀ u ∈ P, u ≤ D) :
    J*P.card ≤ D + J*(J*J*C+1) := by
  classical
  let F (t : ℕ) := P.filter fun u => u ≤ t
  have step (X : ℕ) : J*(F X).card ≤ X + J*(J*J*C+1) := by
    induction X using Nat.strong_induction_on with
    | h X ih =>
      by_cases small : X ≤ J*J*C
      · have incl : F X ⊆ range (X+1) := by
          intro x hx
          exact mem_range.mpr (by have := (mem_filter.mp hx).2; omega)
        have cc := card_le_card incl
        rw [card_range] at cc
        have := Nat.mul_le_mul_left J (show (F X).card ≤ J*J*C+1 by omega)
        omega
      let t := X/J
      have ht : t < X := Nat.div_lt_self (by omega) (by omega)
      let S := P.filter fun u => u ≤ X ∧ X < J*u
      have bound := prev X S (by
        intro x hx
        have h := (mem_filter.mp hx).2
        have hp : 0 < x := by
          by_contra! hz
          simp [show x=0 by omega] at h
        exact ⟨hp,h.2.le,h.1⟩) (free_shell (by omega : 0<J) allLifts free X)
      have envelope := pay_shell hJ hr bound (Nat.mul_div_le X J) (le_of_not_ge small)
      have part := (F X).card_filter_add_card_filter_not (fun x => t < x)
      have hiff (x : ℕ) : t<x ↔ X<J*x := by
        dsimp [t]
        rw [Nat.div_lt_iff_lt_mul (by omega : 0<J), Nat.mul_comm]
      have eq₁ : ((F X).filter fun x => t<x) = S := by
        ext x
        simp only [F,S,mem_filter,hiff]
        tauto
      have eq₂ : ((F X).filter fun x => ¬t<x) = F t := by
        ext x
        simp only [F,mem_filter]
        constructor
        · rintro ⟨⟨hx, _⟩, hs⟩
          exact ⟨hx, by omega⟩
        · rintro ⟨hx, hs⟩
          exact ⟨⟨hx, by omega⟩, by omega⟩
      rw [eq₁,eq₂] at part
      have hi := ih t ht
      have hparts := congrArg (fun k => J*k) part
      change J*S.card + t ≤ X at envelope
      rw [Nat.mul_add] at hparts
      omega
  have h := step D
  have eq : F D = P := filter_eq_self.mpr within
  simpa only [eq] using h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma layers_count {r J N a E K R P B : ℕ} (hJ : 1 ≤ J) (hr : J ≤ r+1)
    (lo : J*a ≤ N) (imageBound : r*R ≤ a+E) (fullSub : P ≤ R)
    (fullBound : J*P ≤ N-J*a+K) (count : B ≤ (J-1)*R+P) :
    (r+1)*B ≤ N + J*E + K := by
  have c := Nat.mul_le_mul_left (r+1) count
  have i := Nat.mul_le_mul_left J imageBound
  have p := Nat.mul_le_mul_left (r+1-J) fullSub
  have hj : J-1+1=J := by omega
  have ht : r+1-J+J=r+1 := by omega
  have idj := congrArg (fun k : ℕ => (r+1)*k*R) hj
  have idp := congrArg (fun k : ℕ => k*P) ht
  have idr := congrArg (fun k : ℕ => k*R) ht
  have dec := Nat.sub_add_cancel lo
  nlinarith only [c, i, p, fullBound, idj, idp, idr, dec]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma layer_tail {r J a N E C : ℕ} {A B : Finset ℕ} (hJ : 3 ≤ J) (hr : J < r)
    (ha : 0 < a) (hain : a ∈ A) (lo : J*a ≤ N) (hi : N ≤ (J+1)*a)
    (subA : B ⊆ A) (sub : B ⊆ Ioc a N) (free : Free r A)
    (imageBound : r*(B.image (·%a)).card ≤ a+E) (prev : Shell r J C) :
    (r+1)*B.card ≤ N+J*E+J*(J*J*C+1) := by
  classical
  let P := FullColumns.complete B a J
  have completeLift (u : ℕ) (hu : u ∈ P) (k : ℕ) (hk : k ∈ Icc 1 J) :
      k*a+u ∈ B := (mem_filter.mp hu).2 k hk
  have bounds (u) (hu : u ∈ P) : u ≤ N-J*a := by
    have := (mem_Ioc.mp (sub (completeLift u hu J (mem_Icc.mpr ⟨by omega,le_rfl⟩)))).2
    omega
  have last := complete_bound hJ hr
    (fun u hu k hk => subA (completeLift u hu k hk)) free prev bounds
  have layers (b : ℕ) (hb : b ∈ B) : b / a ∈ Icc 1 J := by
    have mem := mem_Ioc.mp (sub hb)
    have strict : b < (J+1)*a := by
      by_contra! hbr
      have eq : b = (J+1)*a := by omega
      have dv : a ∣ b := eq ▸ dvd_mul_left _ _
      have hsum : a ∣ ∑ _i : Fin r, b := by
        simpa using dv.trans (dvd_mul_left b r)
      exact free a hain (fun _ => b) (fun _ => subA hb) (fun _ => mem.1) hsum
    refine mem_Icc.mpr ⟨Nat.div_pos mem.1.le ha, ?_⟩
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha).mpr strict)
  have subR : P ⊆ B.image (·%a) := filter_subset _ _
  exact layers_count (by omega) (by omega) lo imageBound (card_le_card subR) last
    (FullColumns.card_bound (by omega : 0<J) layers)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma medium_quotient {r a d N : ℕ} (hr : 3 ≤ r) (han : a ≤ N) (shell : N ≤ r*a)
    (hd : 4*r*r*(r+1) < d) (large : 4*(r+1) < a/d)
    (B : Finset ℕ) (sub : B ⊆ Ioc a N)
    (quot : r * (B.image (fun x => x%d)).card ≤ d+r-2) :
    (r+1)*B.card ≤ N+r*(r+1) := by
  classical
  let R := B.image (fun x => x%d)
  change r*R.card ≤ d+r-2 at quot
  let t := (N-a)/d
  have hdpos : 0 < d := by omega
  have hperiod : t*d ≤ N-a := Nat.div_mul_le_self _ _
  have dsmall := (Nat.mul_le_mul_right d large.le).trans (Nat.div_mul_le_self _ _)
  have hMul : t*(4*r*r*(r+1)) ≤ r*a := by
    exact (Nat.mul_le_mul_left t hd.le).trans (hperiod.trans (by omega))
  have htr : t*(4*r*(r+1)) ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<r)
    convert hMul using 1 <;> ring
  have len : N-a < (t+1)*d := by
    rw [Nat.succ_mul]
    have rem := Nat.mod_add_div (N-a) d
    have hrem := Nat.mod_lt (N-a) hdpos
    dsimp [t]
    rw [Nat.mul_comm ((N-a)/d) d]
    omega
  have count : B.card ≤ (t+1)*R.card := by
    apply OMA.Erdos13UpperShell.count_residues_in_blocks hdpos
    intro x hx
    have h := mem_Ioc.mp (sub hx)
    exact mem_Ioc.mpr ⟨h.1, by omega⟩
  have hcount := Nat.mul_le_mul_left r count
  have qbound := Nat.mul_le_mul_left (t+1) (show r*R.card ≤ d+r by omega)
  have hbase : r*B.card ≤ N-a+d+t*r+r := by
    nlinarith only [hcount,qbound,hperiod]
  have L := Nat.mul_le_mul_left (r+1) hbase
  have smallSum : (r+1)*d+(r+1)*t*r ≤ a := by
    nlinarith only [htr,dsmall,Nat.zero_le ((r+1)*d), Nat.zero_le ((r+1)*t*r)]
  have hl : r*((r+1)*B.card) ≤ r*(N+(r+1)) := by
    have dec := congrArg (fun z : ℕ => (r+1)*z) (Nat.sub_add_cancel han)
    nlinarith only [L, dec, smallSum, shell]
  have bound := Nat.le_of_mul_le_mul_left hl (by omega : 0<r)
  have hr' := Nat.mul_le_mul_right (r+1) (show 1≤r by omega)
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma next_shell {r J C : ℕ} (hJ : 3 ≤ J) (hr : J < r) (prev : Shell r J C) :
    ∃ K : ℕ, Shell r (J+1) K := by
  classical
  let L := 4*r*r*(r+1)
  let E := 4*(r+1)*r
  let K := C + r*(r+1) + J*E + J*(J*J*C+1)
  refine ⟨K + (r+1)*(L+1), ?_⟩
  intro N A sub free
  have pos (a : ℕ) (ha : a ∈ A) := (sub _ ha).1
  rw [← Nat.add_assoc N K]
  apply OMA.Erdos13UpperShell.select_large_quotient (L := L) A pos
    (OMA.Erdos13Cyclic.witness_of_free (by omega) free pos)
  intro a hain d hd hdvd hres
  let B := A.filter fun x => a < x
  change (r+1)*B.card ≤ N + K
  have hB : B ⊆ Ioc a N := by
    intro x hx
    have h := mem_filter.mp hx
    exact mem_Ioc.mpr ⟨h.2,(sub x h.1).2.2⟩
  have hFree : Free r B := fun x hx b hb => free _ (mem_filter.mp hx).1 b
    (fun i => (mem_filter.mp (hb i)).1)
  have ha := (sub a hain).1
  have hi := (sub a hain).2.1
  have han := (sub a hain).2.2
  by_cases earlier : N ≤ J*a
  · have h := prev N B (by
      intro x hx
      have hI := mem_Ioc.mp (hB hx)
      exact ⟨by omega, earlier.trans (Nat.mul_le_mul_left J hI.1.le), hI.2⟩) hFree
    dsimp [K]
    omega
  by_cases large : 4*(r+1) < a/d
  · have shell : N ≤ r*a := hi.trans (Nat.mul_le_mul_right a hr)
    have h := medium_quotient (r := r) (by omega) han shell hd large B hB hres
    dsimp [K]
    omega
  · have dpos : 0 < d := by dsimp [L] at hd; omega
    have fib := OMA.Erdos13Cyclic.residue_bound_of_quotient B ha dpos hdvd hres
    have imageBound : r * (B.image (·%a)).card ≤ a+E :=
      fib.trans (Nat.add_le_add_left (Nat.mul_le_mul_right r (show a/d ≤ 4*(r+1) by omega)) a)
    have h := layer_tail hJ hr ha hain (by omega : J*a ≤ N) hi
      (show B ⊆ A by exact filter_subset _ _) hB free imageBound prev
    dsimp [K]
    omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem shell_to_arity (r : ℕ) (hr : 3 ≤ r) : ∃ C : ℕ, Shell r r C := by
  have go (j : ℕ) : j+3 ≤ r → ∃ C : ℕ, Shell r (j+3) C := by
    induction j with
    | zero =>
      intro _
      exact ⟨(128*r + 24*((r+1)*(16*r+1)+32*r+1)+2) + (r+1)*(64*r+1),
        fun N A h f => by simpa only [Nat.add_assoc] using
          OMA.Erdos13UpperShell.bound_on_third_shell hr A h f⟩
    | succ j ih =>
      intro h
      obtain ⟨C, old⟩ := ih (by omega)
      exact next_shell (by omega) (by omega) old
  simpa only [Nat.sub_add_cancel hr] using go (r-3) (by omega)

end OMA.Erdos13ManyLayers
end
section
namespace OMA.Erdos13ManyLayers
open Finset FullColumns OMA.Erdos13UpperShell
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma gap_factor_strict {r J : ℕ} (hJ : 3 ≤ J) (hr : J < r) :
    (4*J+1)*J + 4*(r+1) + 1 ≤ 4*J*(r+1) := by
  have de : r-(J+1)+(J+1)=r := by omega
  have hj1 : J-1+1=J := by omega
  have e1 := congrArg (fun z : ℕ => J*z) de
  have e2 := congrArg (fun z : ℕ => z*(r-(J+1))) hj1
  nlinarith only [hJ,de,hj1,e1,e2,Nat.zero_le ((J-1)*(r-(J+1)))]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma pay_shell_strict {r J X C t b : ℕ} (hJ : 3 ≤ J) (hr : J < r)
    (cap : (r+1)*b ≤ X+C) (round : J*t ≤ X) (big : J*(4*J+1)*C ≤ X) :
    (4*J+1)*b+4*t ≤ 4*X := by
  have hcap := Nat.mul_le_mul_left (J*(4*J+1)) cap
  have hround := Nat.mul_le_mul_left (4*(r+1)) round
  have factor := Nat.mul_le_mul_right X (gap_factor_strict hJ hr)
  have hcombine : J*(r+1)*((4*J+1)*b+4*t) ≤ J*(r+1)*(4*X) := by
    nlinarith only [hcap, hround, factor, big]
  exact Nat.le_of_mul_le_mul_left hcombine (by positivity)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma complete_bound_strict {r a J C D : ℕ} (hJ : 3 ≤ J) (hr : J < r) {A P : Finset ℕ}
    (allLifts : ∀ u ∈ P, ∀ k ∈ Icc 1 J, k*a+u ∈ A) (free : Free r A)
    (prev : Shell r J C) (within : ∀ u ∈ P, u ≤ D) :
    (4*J+1)*P.card ≤ 4*D + (4*J+1)*(J*(4*J+1)*C+1) := by
  classical
  let F (t : ℕ) := P.filter fun u => u ≤ t
  have step (X : ℕ) : (4*J+1)*(F X).card ≤ 4*X + (4*J+1)*(J*(4*J+1)*C+1) := by
    induction X using Nat.strong_induction_on with
    | h X ih =>
      by_cases small : X ≤ J*(4*J+1)*C
      · have incl : F X ⊆ range (X+1) := by
          intro x hx
          exact mem_range.mpr (by have := (mem_filter.mp hx).2; omega)
        have cc := card_le_card incl
        rw [card_range] at cc
        have := Nat.mul_le_mul_left (4*J+1) (show (F X).card ≤ J*(4*J+1)*C+1 by omega)
        omega
      let t := X/J
      have ht : t < X := Nat.div_lt_self (by omega) (by omega)
      let S := P.filter fun u => u ≤ X ∧ X < J*u
      have bound := prev X S (by
        intro x hx
        have h := (mem_filter.mp hx).2
        have hp : 0 < x := by
          by_contra! hz
          simp [show x=0 by omega] at h
        exact ⟨hp,h.2.le,h.1⟩) (free_shell (by omega : 0<J) allLifts free X)
      have envelope := pay_shell_strict hJ hr bound (Nat.mul_div_le X J) (le_of_not_ge small)
      have part := (F X).card_filter_add_card_filter_not (fun x => t < x)
      have hiff (x : ℕ) : t<x ↔ X<J*x := by
        dsimp [t]
        rw [Nat.div_lt_iff_lt_mul (by omega : 0<J), Nat.mul_comm]
      have eq₁ : ((F X).filter fun x => t<x) = S := by
        ext x
        simp only [F,S,mem_filter,hiff]
        tauto
      have eq₂ : ((F X).filter fun x => ¬t<x) = F t := by
        ext x
        simp only [F,mem_filter]
        constructor
        · rintro ⟨⟨hx, _⟩, hs⟩
          exact ⟨hx, by omega⟩
        · rintro ⟨hx, hs⟩
          exact ⟨⟨hx, by omega⟩, by omega⟩
      rw [eq₁,eq₂] at part
      have hi := ih t ht
      have hparts := congrArg (fun k => (4*J+1)*k) part
      change (4*J+1)*S.card + 4*t ≤ 4*X at envelope
      rw [Nat.mul_add] at hparts
      omega
  have h := step D
  have eq : F D = P := filter_eq_self.mpr within
  simpa only [eq] using h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma layers_count_strict {r J N a E K R P B : ℕ} (hJ : 3 ≤ J) (hr : J < r)
    (lo : J*a ≤ N) (imageBound : r*R ≤ a+E) (fullSub : P ≤ R)
    (fullBound : (4*J+1)*P ≤ 4*(N-J*a)+K) (count : B ≤ (J-1)*R+P) :
    (4*J*(r+1)+1)*B ≤ 4*J*N+4*J*J*E+J*K := by
  have sub : J-1+1=J := by omega
  have subR := congrArg (fun k : ℕ => k*R) sub
  have single : B ≤ J*R := by nlinarith only [count,fullSub,subR]
  let H := 4*J*r
  let L := (4*J+1)*(J-1)
  have hL : L ≤ H := by
    have hjr := Nat.mul_le_mul_left (4*J) hr.le
    have hjj := congrArg (fun k : ℕ => (4*J+1)*k) sub
    dsimp [L,H]
    nlinarith only [hjr,hjj,Nat.zero_le J]
  have dec := Nat.sub_add_cancel lo
  have hdc := congrArg (fun n : ℕ => 4*J*n) dec
  have cb := Nat.mul_le_mul_left (J*(4*J+1)) count
  have fb := Nat.mul_le_mul_left J fullBound
  have rb := Nat.mul_le_mul_left (4*J*J) imageBound
  have mult := Nat.mul_le_mul_left (H-L) single
  have e := Nat.sub_add_cancel hL
  have eB := congrArg (fun n : ℕ => n*B) e
  have eR := congrArg (fun n : ℕ => n*J*R) e
  have sj := congrArg (fun k : ℕ => (4*J+1)*k*B) sub
  dsimp [H,L] at mult eB eR
  nlinarith only [cb,fb,rb,mult,eB,eR,sj,hdc]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma layer_tail_strict {r J a N E C : ℕ} {A B : Finset ℕ} (hJ : 3 ≤ J) (hr : J < r)
    (ha : 0 < a) (hain : a ∈ A) (lo : J*a ≤ N) (hi : N ≤ (J+1)*a)
    (subA : B ⊆ A) (sub : B ⊆ Ioc a N) (free : Free r A)
    (imageBound : r*(B.image (·%a)).card ≤ a+E) (prev : Shell r J C) :
    (4*J*(r+1)+1)*B.card ≤ 4*J*N+4*J*J*E+J*((4*J+1)*(J*(4*J+1)*C+1)) := by
  classical
  let P := FullColumns.complete B a J
  have completeLift (u : ℕ) (hu : u ∈ P) (k : ℕ) (hk : k ∈ Icc 1 J) :
      k*a+u ∈ B := (mem_filter.mp hu).2 k hk
  have bounds (u) (hu : u ∈ P) : u ≤ N-J*a := by
    have := (mem_Ioc.mp (sub (completeLift u hu J (mem_Icc.mpr ⟨by omega,le_rfl⟩)))).2
    omega
  have last := complete_bound_strict hJ hr
    (fun u hu k hk => subA (completeLift u hu k hk)) free prev bounds
  have layers (b : ℕ) (hb : b ∈ B) : b / a ∈ Icc 1 J := by
    have mem := mem_Ioc.mp (sub hb)
    have strict : b < (J+1)*a := by
      by_contra! hbr
      have eq : b = (J+1)*a := by omega
      have dv : a ∣ b := eq ▸ dvd_mul_left _ _
      have hsum : a ∣ ∑ _i : Fin r, b := by
        simpa using dv.trans (dvd_mul_left b r)
      exact free a hain (fun _ => b) (fun _ => subA hb) (fun _ => mem.1) hsum
    refine mem_Icc.mpr ⟨Nat.div_pos mem.1.le ha, ?_⟩
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha).mpr strict)
  have subR : P ⊆ B.image (·%a) := filter_subset _ _
  exact layers_count_strict hJ hr lo imageBound (card_le_card subR) last
    (FullColumns.card_bound (by omega : 0<J) layers)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma medium_quotient_strict {r a d N : ℕ} (hr : 3 ≤ r) (han : a ≤ N) (shell : N ≤ r*a)
    (hd : 4*r*r*(r+1) < d) (large : 4*(r+1) < a/d)
    (B : Finset ℕ) (sub : B ⊆ Ioc a N)
    (quot : r * (B.image (fun x => x%d)).card ≤ d+r-2) :
    (2*r*r*(r+1)+1)*B.card ≤ 2*r*r*N+2*r*r*(r+1) := by
  classical
  let R := B.image (fun x => x%d)
  change r*R.card ≤ d+r-2 at quot
  let t := (N-a)/d
  have hdpos : 0 < d := by omega
  have hperiod : t*d ≤ N-a := Nat.div_mul_le_self _ _
  have dsmall := (Nat.mul_le_mul_right d large.le).trans (Nat.div_mul_le_self _ _)
  have hMul : t*(4*r*r*(r+1)) ≤ r*a := by
    exact (Nat.mul_le_mul_left t hd.le).trans (hperiod.trans (by omega))
  have htr : t*(4*r*(r+1)) ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<r)
    convert hMul using 1 <;> ring
  have len : N-a < (t+1)*d := by
    rw [Nat.succ_mul]
    have rem := Nat.mod_add_div (N-a) d
    have hrem := Nat.mod_lt (N-a) hdpos
    dsimp [t]
    rw [Nat.mul_comm ((N-a)/d) d]
    omega
  have count : B.card ≤ (t+1)*R.card := by
    apply OMA.Erdos13UpperShell.count_residues_in_blocks hdpos
    intro x hx
    have h := mem_Ioc.mp (sub hx)
    exact mem_Ioc.mpr ⟨h.1, by omega⟩
  have hcount := Nat.mul_le_mul_left r count
  have qbound := Nat.mul_le_mul_left (t+1) (show r*R.card ≤ d+r by omega)
  have hbase : r*B.card ≤ N-a+d+t*r+r := by
    nlinarith only [hcount,qbound,hperiod]
  have L := Nat.mul_le_mul_left (r+1) hbase
  have dec := congrArg (fun z : ℕ => (r+1)*z) (Nat.sub_add_cancel han)
  have hl : 2*r*((r+1)*B.card)+a ≤ 2*r*N+2*r*(r+1) := by
    nlinarith only [L,dec,htr,dsmall,shell]
  have length := card_le_card sub
  rw [Nat.card_Ioc] at length
  have card : B.card ≤ r*a := by omega
  have scaled := Nat.mul_le_mul_left r hl
  nlinarith only [card,scaled]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma lift_gain {r M t N C D b : ℕ} (le : t ≤ M) (major : (r+1)*b ≤ N+C)
    (strict : (t*(r+1)+1)*b ≤ t*N+D) :
    (M*(r+1)+1)*b ≤ M*N+(D+M*C) := by
  have mult := Nat.mul_le_mul_left (M-t) major
  have h := Nat.sub_add_cancel le
  have hb := congrArg (fun k : ℕ => k*(r+1)*b) h
  have hn := congrArg (fun k : ℕ => k*N) h
  have hc := Nat.mul_le_mul_right C (Nat.sub_le M t)
  nlinarith only [mult,strict,hb,hn,hc]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem sparse_top_stability_scaled (r M : ℕ) (hr : 3 ≤ r) (base : 24 ≤ M)
    (medium : 2*r*r ≤ M) (layers : 4*r ≤ M) :
    ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
      (∀ a ∈ A, 0 < a ∧ (r+1)*m ≤ r*a ∧ a ≤ (r+1)*m) → Free r A →
      2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
      (M*(r+1)+1)*A.card ≤ M*((r+1)*m)+K := by
  classical
  obtain ⟨C, prev⟩ := shell_to_arity r hr
  let D₃ := (3072*r + 2*(25*(100*((r+1)*(16*r+1)+32*r+1)+1))) +
    (24*(r+1)+1)*(64*r+1)
  let L := 4*r*r*(r+1)
  let E := 4*(r+1)*r
  let Dm := 2*r*r*(r+1)
  let Dj := 4*r*r*E+r*((4*r+1)*(r*(4*r+1)*C+1))
  let D := D₃+Dm+Dj
  refine ⟨D+M*C+(M*(r+1)+1)*(L+1), ?_⟩
  intro m A sub free sparse
  let N := (r+1)*m
  have pos (a) (ha : a ∈ A) := (sub a ha).1
  change (M*(r+1)+1)*A.card ≤ M*N+(D+M*C+(M*(r+1)+1)*(L+1))
  rw [← Nat.add_assoc (M*N)]
  apply select_large_scaled A pos (OMA.Erdos13Cyclic.witness_of_free (by omega) free pos)
  intro a hain d hd hdvd quot
  let B := A.filter fun x => a < x
  change (M*(r+1)+1)*B.card ≤ M*N+(D+M*C)
  have hBA : B ⊆ A := filter_subset _ _
  have hB : B ⊆ Ioc a N := fun x hx => mem_Ioc.mpr
    ⟨(mem_filter.mp hx).2,(sub x (hBA hx)).2.2⟩
  have freeB : Free r B := fun x hx b hb => free _ (hBA hx) b (fun i => hBA (hb i))
  have major := prev N B (fun x hx => sub x (hBA hx)) freeB
  have ha := pos a hain
  have han : a ≤ N := (sub a hain).2.2
  have span : N ≤ r*a := (sub a hain).2.1
  by_cases third : N ≤ 3*a
  · have sub3 (x) (hx : x ∈ B) : 0 < x ∧ N ≤ 3*x ∧ x ≤ N := by
      have h := mem_Ioc.mp (hB hx)
      exact ⟨pos x (hBA hx),by omega,h.2⟩
    have card := card_le_card (inter_subset_inter (Subset.rfl (s := Ioc (r*m) N)) hBA)
    have sp : 2*(Ioc (r*m) N ∩ B).card ≤ m := (Nat.mul_le_mul_left 2 card).trans sparse
    have strong : (24*(r+1)+1)*B.card ≤ 24*N+D₃ := by
      simpa only [N,D₃,Nat.add_assoc] using stability_third hr B sub3 freeB sp
    apply lift_gain base major
    exact strong.trans (Nat.add_le_add_left (by dsimp [D]; omega) _)
  by_cases big : 4*(r+1) < a/d
  · have strong := medium_quotient_strict hr han span hd big B hB quot
    apply lift_gain medium major
    exact strong.trans (Nat.add_le_add_left (by dsimp [D,Dm]; omega) _)
  · let J := (N-1)/a
    have hJ : 3 ≤ J := by
      apply (Nat.le_div_iff_mul_le ha).mpr
      omega
    have Jlt : J < r := by
      apply (Nat.div_lt_iff_lt_mul ha).mpr
      omega
    have hLo : J*a ≤ N := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have hi : N ≤ (J+1)*a := by
      have ex := Nat.mod_add_div (N-1) a
      have rem := Nat.mod_lt (N-1) ha
      change N ≤ ((N-1)/a+1)*a
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm ((N-1)/a) a]
      omega
    have dpos : 0 < d := by omega
    have fiber := OMA.Erdos13Cyclic.residue_bound_of_quotient B ha dpos hdvd quot
    have rB := fiber.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right r (show a/d ≤ 4*(r+1) by omega)) a)
    have prevJ : Shell r J C := by
      intro X S hS f
      exact prev X S (fun x hx => ⟨(hS x hx).1,(hS x hx).2.1.trans
        (Nat.mul_le_mul_right x Jlt.le),(hS x hx).2.2⟩) f
    have est := layer_tail_strict hJ Jlt ha hain hLo hi hBA hB free rB prevJ
    have leM := (Nat.mul_le_mul_left 4 Jlt.le).trans layers
    apply lift_gain leM major
    have num : 4*J*J*E+J*((4*J+1)*(J*(4*J+1)*C+1)) ≤ Dj := by
      dsimp [Dj]
      gcongr <;> omega
    change (4*J*(r+1)+1)*B.card ≤ 4*J*N+4*J*J*E+J*((4*J+1)*(J*(4*J+1)*C+1)) at est
    dsimp [D]
    omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem sparse_top_stability (r : ℕ) (hr : 3 ≤ r) :
    ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
      (∀ a ∈ A, 0 < a ∧ (r+1)*m ≤ r*a ∧ a ≤ (r+1)*m) → Free r A →
      2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
      (24*r*r*(r+1)+1)*A.card ≤ 24*r*r*((r+1)*m)+K := by
  apply sparse_top_stability_scaled
  · exact hr
  · nlinarith [Nat.mul_le_mul hr hr]
  · gcongr <;> decide
  · have h := Nat.mul_le_mul_right r (show 1≤r by omega)
    nlinarith only [h,Nat.zero_le (r*r)]

end OMA.Erdos13ManyLayers
end
section
namespace Erdos13ColumnModulo
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma allocate_mixed (m : ℕ) (l u : Fin m → ℕ) (k : ℕ)
    (each : ∀ i, l i ≤ u i) (low : ∑ i, l i ≤ k) (high : k ≤ ∑ i, u i) :
    ∃ f : Fin m → ℕ, (∀ i, l i ≤ f i ∧ f i ≤ u i) ∧ ∑ i, f i = k := by
  induction m generalizing k with
  | zero => exact ⟨fun i => i.elim0,fun i => i.elim0,by simpa [eq_comm] using high⟩
  | succ m ih =>
    let x := min (u 0) (k-∑ i : Fin m, l i.succ)
    rw [Fin.sum_univ_succ] at low high
    have part_bound : (∑ i : Fin m, l i.succ) ≤ ∑ i : Fin m, u i.succ :=
      sum_le_sum fun i _ => each i.succ
    have tail := ih (fun i => l i.succ) (fun i => u i.succ) (k-x) (fun i => each i.succ)
      (by dsimp [x]; omega) (by dsimp [x]; omega)
    obtain ⟨f,hf,hs⟩ := tail
    refine ⟨Fin.cons x f, Fin.forall_fin_succ.mpr ⟨?_,?_⟩,?_⟩
    · simp only [Fin.cons_zero]
      have := each 0
      dsimp [x]
      omega
    · simpa using hf
    · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hs]
      dsimp [x]
      omega

end Erdos13ColumnModulo
end
section
namespace Erdos13ColumnModulo
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma choose_base {r j n : ℕ} (hr : 3 ≤ r) (hj : 0 < j) (nc : n ≤ r)
    (top : 2*(r+j) ≤ r*r+1) (c : ℤ)
    (cl : (n:ℤ)-r < c) (cu : c < (r+j:ℕ)) :
    ∃ h : ℕ, 1 ≤ h ∧ h < r ∧
      (n:ℤ) ≤ j*h+c ∧ (((r+j)*h:ℕ):ℤ)+c ≤ (r*r:ℕ) := by
  by_cases simple : (n:ℤ) ≤ j+c
  · refine ⟨1,le_rfl,by omega,by simpa using simple,?_⟩
    rw [Nat.mul_one]
    omega
  let m := ((n:ℤ)-c).toNat
  have mval : (m:ℤ)=(n:ℤ)-c := by dsimp [m]; omega
  have mcap : m < r := by omega
  have jm : j < m := by omega
  let h := (m-1)/j+1
  have hmin : (h-1)*j < m := by
    have bound := Nat.div_mul_le_self (m-1) j
    dsimp [h]
    exact lt_of_le_of_lt bound (Nat.sub_lt (lt_trans hj jm) (by decide))
  have hmax : m ≤ h*j := by
    have rem := Nat.mod_add_div (m-1) j
    have lt := Nat.mod_lt (m-1) hj
    dsimp [h]
    rw [Nat.add_mul,Nat.one_mul]
    rw [mul_comm j _] at rem
    omega
  have h1 : 1 ≤ h := Nat.succ_pos _
  have hdec : h-1+1=h := by omega
  have part := congrArg (fun z : ℕ => z*j) hdec
  have hm : h ≤ m := by
    have h := Nat.mul_le_mul_left (h-1) hj
    rw [Nat.mul_one] at h
    omega
  have min : (n:ℤ) ≤ j*h+c := by
    rw [Nat.mul_comm] at hmax
    zify at hmax
    omega
  refine ⟨h,h1,by omega,min,?_⟩
  have extra : h*j ≤ m+j-1 := by nlinarith only [hmin, part, Nat.sub_add_cancel (show 1 ≤ m+j by omega)]
  by_cases one : j=1
  · subst j
    simp only [Nat.mul_one,Nat.add_sub_cancel] at extra
    have z := Nat.mul_le_mul_left r (show h ≤ r-1 by omega)
    have dec : r-1+1=r := by omega
    have ident := congrArg (fun x : ℕ => r*x) dec
    zify at extra nc z ident ⊢
    nlinarith only [z,ident,extra,mval,nc]
  · have h2 := Nat.mul_le_mul_left (h-1) (show 2≤j by omega)
    have bound : 2*h≤r+1 := by omega
    have cap : h ≤ r-2 := by omega
    have z := Nat.mul_le_mul_left r cap
    have dec : r-2+2=r := by omega
    have ident := congrArg (fun x : ℕ => r*x) dec
    have extra' : h*j ≤ m+j := by omega
    zify at extra' nc z ident jm mcap ⊢
    nlinarith only [z,ident,extra',nc,jm,mcap,mval]

end Erdos13ColumnModulo
end
section
namespace Erdos13ColumnModulo
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma dilate_range {r a j : ℕ} {A P : Finset ℕ} (hr : 3 ≤ r) (hj : 0 < j) (top : 2*(r+j) ≤ r*r+1)
    (off : ∀ u ∈ P, 0 < u ∧ u < a)
    (lifts : ∀ u ∈ P, ∀ j ∈ Icc 1 r, j*a+u ∈ A)
    (free : FullColumns.Free r A) (u : ℕ) (hu : u ∈ P)
    (v : Fin r → ℕ) (hv : ∀ i, v i ∈ P) :
    ¬ (∑ i, v i) ≡ (r+j)*u [MOD a] := by
  classical
  intro eqmod
  obtain ⟨c,hc⟩ := Nat.modEq_iff_dvd.mp eqmod
  let n := (univ.filter (fun i : Fin r => v i ≤ u)).card
  have nc : n ≤ r := by simpa [n] using card_filter_le (s := (univ : Finset (Fin r))) (fun i => v i ≤ u)
  have sum_cap : (∑ i, v i) ≤ n*u+(r-n)*(a-1) := by
    have loc (i : Fin r) : v i ≤ if v i ≤ u then u else a-1 := by
      split
      · assumption
      · have := (off _ (hv i)).2
        omega
    have h := sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ => loc i)
    have count := (univ : Finset (Fin r)).card_filter_add_card_filter_not (fun i => v i ≤ u)
    simp only [card_univ,Fintype.card_fin] at count
    simpa only [sum_ite,sum_const,nsmul_eq_mul, Nat.cast_id,
      show #(univ.filter fun i : Fin r => ¬ v i ≤ u) = r-n by dsimp [n]; omega] using h
  have small : (∑ i, v i) + n*a < (r+j)*u+r*a := by
    have nd := Nat.sub_add_cancel nc
    have ru := Nat.mul_le_mul_right u nc
    have aux := congrArg (fun z : ℕ => z*a) nd
    have xpos := (off u hu).1
    have uj := Nat.mul_le_mul_right u hj
    nlinarith only [sum_cap,ru,aux,xpos,uj,Nat.mul_le_mul_left (r-n) (Nat.sub_le a 1)]
  have pos := (off u hu).1
  have ua := (off u hu).2
  have ksmall : (r+j)*u < (r+j)*a := Nat.mul_lt_mul_of_pos_left ua (by omega)
  push_cast at hc
  have cmin : (n:ℤ) - r < c := by
    by_contra! hn
    have hz := mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg a)
    zify at small
    nlinarith only [hc,hz,small]
  have cmax : c < (r+j:ℕ) := by
    by_contra! hn
    have hz := mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg a)
    zify at ksmall
    have nn : (0:ℤ) ≤ ∑ i,(v i:ℤ) := sum_nonneg (fun i _ => Int.natCast_nonneg _)
    push_cast at hz
    nlinarith only [hc,hz,ksmall,nn]
  obtain ⟨h,h1,hcap,hlow,upper⟩ := choose_base hr hj nc top c cmin cmax
  let K := (((r+j)*h:ℕ)+c).toNat
  have Kint : (K:ℤ)=((r+j)*h:ℕ)+c := by
    apply Int.toNat_of_nonneg
    rw [Nat.add_mul]
    push_cast
    nlinarith only [hlow,Int.natCast_nonneg n, mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg h)]
  let l (i : Fin r) := h + if v i ≤ u then 1 else 0
  have lsum : ∑ i,l i = r*h+n := by simp [l,sum_add_distrib,n]
  have minK : ∑ i,l i ≤ K := by
    rw [lsum]
    have id : (r+j)*h=r*h+j*h := by ring
    zify at id ⊢
    push_cast at Kint
    omega
  obtain ⟨f,hf,hfs⟩ := allocate_mixed r l (fun _ => r) K
    (fun i => by dsimp [l]; split <;> omega) minK (by simpa using (show K ≤ r*r by omega))
  have base := lifts u hu h (mem_Icc.mpr ⟨h1,by omega⟩)
  apply free _ base (fun i => f i*a+v i)
  · intro i
    apply lifts _ (hv i) _ (mem_Icc.mpr ⟨?_,(hf i).2⟩)
    have o := (hf i).1
    dsimp [l] at o
    split at o <;> omega
  · intro i
    have o := (hf i).1
    dsimp [l] at o
    split at o
    · have F := Nat.mul_le_mul_right a o
      have := (off _ hu).2
      rw [Nat.add_mul,Nat.one_mul] at F
      omega
    · have F := Nat.mul_le_mul_right a o
      simp only [Nat.add_zero] at F
      omega
  · refine ⟨r+j,?_⟩
    rw [sum_add_distrib,←sum_mul,hfs]
    zify at Kint hc ⊢
    push_cast at *
    nlinarith only [Kint,hc]

end Erdos13ColumnModulo
end
section
namespace Erdos13ColumnModulo
open Finset
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma coprime_scalar {q k : ℕ} (cop : k.Coprime q) :
    Function.Injective (fun x : ZMod q => k • x) := by
  intro x y h
  simpa only [nsmul_eq_mul] using ((ZMod.isUnit_iff_coprime k q).mpr cop).mul_right_inj.mp
    (show (k : ZMod q)*x = k*y by simpa [nsmul_eq_mul] using h)

end Erdos13ColumnModulo
end
section
namespace Erdos13ColumnModulo
open Finset
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem reduce_columns {r a L : ℕ} (ha : 0 < a) (P : Finset ℕ) (hne : P.Nonempty)
    (excl : ∀ u ∈ P, ∀ j ∈ Ioc r (r+L), ∀ v : Fin r → ℕ,
      (∀ i,v i ∈ P) → ¬ (∑ i,v i) ≡ j*u [MOD a]) :
    ∃ q : ℕ, ∃ hq : 0 < q, q ∣ a ∧
      let R := P.image (fun x : ℕ => (x : ZMod q))
      (r • R).addStab = {0} ∧
        ∀ x ∈ R, ∀ j ∈ Ioc r (r+L), j • x ∉ r • R := by
  classical
  let : NeZero a := ⟨ha.ne'⟩
  let B := P.image (fun x : ℕ => (x : ZMod a))
  let S := r • B
  have hB : B.Nonempty := hne.image _
  have hS : S.Nonempty := hB.nsmul
  let H := AddAction.stabilizer (ZMod a) (S : Set (ZMod a))
  let Q := ZMod a ⧸ H
  let π := QuotientAddGroup.mk' H
  let g : Q := π 1
  let q := Nat.card Q
  let : Fintype Q := Fintype.ofFinite _
  have hq : 0 < q := by dsimp [q]; rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  let : NeZero q := ⟨hq.ne'⟩
  have generates (x : Q) : x ∈ AddSubgroup.zmultiples g := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective H x
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨(z.val : ℤ),?_⟩
    rw [natCast_zsmul]
    change z.val • π 1 = π z
    rw [←map_nsmul]
    simp [nsmul_eq_mul]
  let e : ZMod q ≃+ Q := zmodAddEquivOfGenerator generates rfl
  let p := e.symm.toAddMonoidHom.comp π
  have p1 : p 1 = 1 := zmodAddEquivOfGenerator_symm_apply_generator generates rfl
  have pn (x : ℕ) : p (x : ZMod a) = (x : ZMod q) := by
    calc
      p (x : ZMod a) = p (x • (1 : ZMod a)) := by simp [nsmul_eq_mul]
      _ = x • p 1 := map_nsmul _ _ _
      _ = x := by rw [p1]; simp [nsmul_eq_mul]
  have surj : Function.Surjective p := e.symm.surjective.comp (QuotientAddGroup.mk'_surjective H)
  have fix (z : ZMod a) : z ∈ H ↔ z +ᵥ S = S := by
    change z ∈ AddAction.stabilizer (ZMod a) (S : Set (ZMod a)) ↔ _
    rw [AddAction.mem_stabilizer_iff,←Finset.coe_vadd_finset,Finset.coe_inj]
  have sat (z : ZMod a) : p z ∈ S.image p ↔ z ∈ S := by
    refine ⟨?_,mem_image_of_mem _⟩
    intro hz
    obtain ⟨y,hy,hEq⟩ := mem_image.mp hz
    have eqπ : π y = π z := e.symm.injective hEq
    have hmem : z-y ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp eqπ.symm
    have hfix := vadd_mem_vadd_finset (a := z-y) hy
    rw [(fix _).mp hmem] at hfix
    simpa [vadd_eq_add] using hfix
  let R := P.image (fun x : ℕ => (x : ZMod q))
  have mapped : S.image p = r • R := by
    have m : B.image p = R := by
      dsimp [B,R]
      rw [image_image]
      exact image_congr fun x _ => pn x
    exact (Finset.image_nsmul p B r).trans (congrArg (r • ·) m)
  refine ⟨q,hq,?_,?_,?_⟩
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [←pn a]
  · ext w
    change w ∈ (r • R).addStab ↔ _
    rw [←mapped,mem_singleton,mem_addStab (hS.image _)]
    constructor
    · obtain ⟨z,rfl⟩ := surj w
      intro hw
      have hz : z ∈ H := (fix _).mpr (by
        apply Finset.eq_of_subset_of_card_le _ (by simp)
        intro v hv
        obtain ⟨y,hy,rfl⟩ := mem_vadd_finset.mp hv
        apply (sat _).mp
        have h := vadd_mem_vadd_finset (a:=p z) (mem_image_of_mem p hy)
        rw [hw] at h
        simpa [vadd_eq_add] using h)
      have hzero := (QuotientAddGroup.eq_zero_iff z).mpr hz
      change e.symm (π z)=0
      rw [show π z =0 from hzero,map_zero]
    · rintro rfl
      simp
  · intro x hx j hj hjx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    change j • (u : ZMod q) ∈ r • R at hjx
    rw [←mapped,←pn u,←map_nsmul,sat] at hjx
    obtain ⟨v,hv⟩ := Finset.mem_nsmul.mp hjx
    have rep (i : Fin r) : ∃ w ∈ P, (w : ZMod a)=(v i:ZMod a) := mem_image.mp (v i).property
    choose b hb be using rep
    apply excl u hu j hj b hb
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_sum,Nat.cast_mul]
    simpa [List.sum_ofFn,be,nsmul_eq_mul] using hv

end Erdos13ColumnModulo
end
section
namespace Erdos13HalfOccupied
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma three_mul_ge_endpoint {r m b a : ℕ} (hr : 3 ≤ r) (hm : 6 ≤ m)
    (half : m < 2*b) (size : r*b ≤ a+r-2) :
    (r+1)*m ≤ 3*a := by
  have h₁ := Nat.mul_le_mul_left r half.le
  have h₂ := Nat.mul_le_mul (show 0 ≤ r-2 by omega) (show 0 ≤ m-6 by omega)
  have hr' : r-2+2=r := by omega
  have hm' : m-6+6=m := by omega
  have hprod := congrArg (fun x : ℕ => x*(m-6+6)) hr'
  have hprod' := congrArg (fun x : ℕ => r*x) hm'
  have heq := congrArg (fun x : ℕ => 2*x) hm'
  have heq' := congrArg (fun x : ℕ => 6*x) hr'
  have hr₂ : 2 ≤ a+r := by omega
  have hs : r*b+2 ≤ a+r := by omega
  nlinarith only [h₁, hprod, hprod', heq, heq', hs, Nat.zero_le ((r-2)*(m-6))]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma half_occupied_bridge {r m C : ℕ} (hr : 3 ≤ r) (A : Finset ℕ)
    (sub : A ⊆ Icc 1 ((r+1)*m))
    (half : m < 2*(Ioc (r*m) ((r+1)*m) ∩ A).card)
    (quotients : ∀ a ∈ A, 3*a < (r+1)*m →
      ∃ q : ℕ, 0 < q ∧ q ∣ a ∧
        (∀ x ∈ A, a < x → ¬ q ∣ x) ∧
        r*((A.filter (fun x => a < x)).image (fun x => x%q)).card ≤ q+r-2)
    (upper : ∀ S ⊆ A, (∀ x ∈ S, (r+1)*m ≤ 3*x) → S.card ≤ m+C) :
    A.card ≤ m + C + (10+5*(r+1)) := by
  classical
  by_cases big : 6 ≤ m
  · let N := (r+1)*m
    let B := Ioc (r*m) N ∩ A
    let D := A.filter (fun a => 3*a < N)
    let U := A.filter (fun a => ¬ 3*a < N)
    have hDU := A.card_filter_add_card_filter_not (fun a => 3*a < N)
    change D.card + U.card = A.card at hDU
    have hU : U.card ≤ m+C := by
      apply upper U (filter_subset _ _)
      intro x hx
      exact le_of_not_gt (mem_filter.mp hx).2
    have hI : B ⊆ Ico (r*m+1) (r*m+1+m) := by
      intro x hx
      have h := mem_Ioc.mp (mem_inter.mp hx).1
      change r*m<x ∧ x≤(r+1)*m at h
      rw [Nat.add_mul, Nat.one_mul] at h
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have hqall (a : ℕ) (ha : a ∈ D) : ∃ q : ℕ, 0 < q ∧ q ∣ a ∧
          (∀ x ∈ A, a < x → ¬ q ∣ x) ∧
          r*((A.filter (fun x => a < x)).image (fun x => x%q)).card ≤ q+r-2 := by
      have h := mem_filter.mp ha
      exact quotients a h.1 h.2
    choose! f fpos fdvd fonly fcard using hqall
    have hexc (a : ℕ) (ha : a ∈ D) : f a ∈ range 5 ∪ Icc (3*m/4-2) (3*m/4+2) := by
      have h := mem_filter.mp ha
      change a ∈ A ∧ 3*a<N at h
      have hab : a ≤ r*m := by
        have hm' : m ≤ r*m := by
          simpa using Nat.mul_le_mul_right m (show 1 ≤ r by omega)
        dsimp [N] at h
        rw [Nat.add_mul, Nat.one_mul] at h
        omega
      have hBT : B ⊆ A.filter (fun x => a < x) := by
        intro x hx
        have ⟨h₁, h₂⟩ := mem_inter.mp hx
        exact mem_filter.mpr ⟨h₂, lt_of_le_of_lt hab (mem_Ioc.mp h₁).1⟩
      have card := card_le_card (image_subset_image (f := fun x => x % f a) hBT)
      have hcap := (Nat.mul_le_mul_left r card).trans (fcard a ha)
      have hpos : 0 < a := (mem_Icc.mp (sub h.1)).1
      rcases force_large_divisor hr (fpos a ha) (Nat.le_of_dvd hpos (fdvd a ha))
          B hI half hcap with exc | good
      · exact exc
      · exact False.elim ((not_lt_of_ge (three_mul_ge_endpoint hr big half good.2)) h.2)
    have hD := exceptional_elements D f m fdvd (fun a ha x hx =>
      fonly a ha x (mem_filter.mp hx).1)
    rw [filter_eq_self.mpr hexc] at hD
    omega
  · have hcard := card_le_card sub
    simp only [Nat.card_Icc, Nat.add_one_sub_one] at hcard
    have := Nat.mul_le_mul_left (r+1) (show m ≤ 5 by omega)
    nlinarith

end Erdos13HalfOccupied
end
section
namespace Erdos13HalfOccupied
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma half_bound_of_shell {r m C : ℕ} (hr : 3 ≤ r) (A : Finset ℕ)
    (sub : A ⊆ Icc 1 ((r+1)*m))
    (free : ∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ a ∣ ∑ i, b i)
    (half : m < 2*(Ioc (r*m) ((r+1)*m) ∩ A).card)
    (upper : ∀ S ⊆ A, (∀ x ∈ S, (r+1)*m ≤ 3*x) → S.card ≤ m+C) :
    A.card ≤ m + C + (10+5*(r+1)) := by
  apply half_occupied_bridge hr A sub half _ upper
  intro a ha hsmall
  apply OMA.Erdos13Cyclic.witness_of_free (by omega : 2 ≤ r) free
    (fun x hx => (mem_Icc.mp (sub hx)).1) a ha
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (Ioc (r*m) ((r+1)*m) ∩ A).card by omega)
  obtain ⟨hI, hA⟩ := mem_inter.mp hx
  have hlarge := (mem_Ioc.mp hI).1
  have hm : m ≤ r*m := by
    simpa using Nat.mul_le_mul_right m (show 1 ≤ r by omega)
  rw [Nat.add_mul, Nat.one_mul] at hsmall
  exact ⟨x, mem_filter.mpr ⟨hA, by omega⟩⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem majority_witness {r : ℕ} (hr : 3 ≤ r) : ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    m < 2*(Ioc (r*m) ((r+1)*m) ∩ A).card →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i := by
  let E := (128*r + 24*((r+1)*(16*r+1)+32*r+1)+2) + (r+1)*(64*r+1)
  refine ⟨E + (10+5*(r+1)), ?_⟩
  intro m A sub large half
  by_contra absent
  have free : FullColumns.Free r A := by
    intro a ha b hb hlt hd
    exact absent ⟨a, ha, b, (fun i => ⟨hb i, hlt i⟩), hd⟩
  have bound : A.card ≤ m+E+(10+5*(r+1)) := by
    apply half_bound_of_shell hr A sub free half
    intro S hS third
    have onS : FullColumns.Free r S := fun a ha b hb => free a (hS ha) b (fun i => hS (hb i))
    have h := OMA.Erdos13UpperShell.bound_on_third_shell hr S
      (fun x hx => ⟨(mem_Icc.mp (sub (hS hx))).1, third x hx, (mem_Icc.mp (sub (hS hx))).2⟩) onS
    have hbound : (r+1)*S.card ≤ (r+1)*m+E := by simpa only [E, Nat.add_assoc] using h
    by_contra! tooMany
    have mul := Nat.mul_le_mul_left (r+1) (show m+E+1 ≤ S.card by omega)
    nlinarith only [hbound, mul, Nat.zero_le (r*E), Nat.zero_le r]
  omega

end Erdos13HalfOccupied
end
section
namespace OMA.Erdos13Cyclic
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem global_residue_bound {r N K : ℕ} (hr : 2 ≤ r) (hK : 0 < K) (A : Finset ℕ)
    (sub : A ⊆ Icc 1 N) (free : FullColumns.Free r A) :
    r * A.card ≤ N + r * (K + 1 + N / K) := by
  classical
  have witness (a) (ha : a ∈ A) : ∃ d : ℕ, 0 < d ∧ d ∣ a ∧
      (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
      r * ((A.filter fun x => a < x).image (fun x => x % d)).card ≤ d+r-2 := by
    by_cases hne : (A.filter fun x => a < x).Nonempty
    · exact witness_of_free hr free (fun x hx => (mem_Icc.mp (sub hx)).1) a ha hne
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨a, (mem_Icc.mp (sub ha)).1, dvd_refl _, ?_, by simp [hne]⟩
      intro b hb hlt
      have hmem : b ∈ A.filter (a < ·) := mem_filter.mpr ⟨hb,hlt⟩
      simp [hne] at hmem
  choose! f pos div later size using witness
  let E := A.filter (fun a => f a ≤ K)
  have small : E.card ≤ K := by
    have count : E.card ≤ (Icc 1 K).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        have h := mem_filter.mp hx
        exact mem_Icc.mpr ⟨pos x h.1,h.2⟩
      · intro x hx y hy he
        have hxA := (mem_filter.mp hx).1
        have hyA := (mem_filter.mp hy).1
        rcases lt_trichotomy x y with h | h | h
        · exact False.elim (later x hxA y hyA h (he ▸ div y hyA))
        · exact h
        · exact False.elim (later y hyA x hxA h (he ▸ div x hxA))
    simpa using count
  let G := A.filter (fun a => K < f a)
  by_cases hn : G.Nonempty
  · let a := G.min' hn
    have hag : a ∈ G := min'_mem _ _
    obtain ⟨haA,hdK⟩ := mem_filter.mp hag
    let d := f a
    let k := (N-a)/d + 1
    let T := A.filter (a < ·)
    have hd : 0 < d := pos a haA
    have hda : d ≤ a := Nat.le_of_dvd (mem_Icc.mp (sub haA)).1 (div a haA)
    have han := (mem_Icc.mp (sub haA)).2
    have kd : k*d ≤ N := by
      have := Nat.div_mul_le_self (N-a) d
      dsimp [k]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have kK : k ≤ N/K := (Nat.le_div_iff_mul_le hK).mpr
      ((Nat.mul_le_mul_left k (show K ≤ d from hdK.le)).trans kd)
    have cover : T ⊆ Ioc a (a + k*d) := by
      intro b hb
      obtain ⟨hbA,hab⟩ := mem_filter.mp hb
      have := (mem_Icc.mp (sub hbA)).2
      have eqn := Nat.mod_add_div (N-a) d
      have rem := Nat.mod_lt (N-a) hd
      rw [mul_comm d _] at eqn
      apply mem_Ioc.mpr
      dsimp [k]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have cnt := OMA.Erdos13UpperShell.count_residues_in_blocks hd cover
    have hres := size a haA
    change r * (T.image (fun x => x % d)).card ≤ d+r-2 at hres
    have res' : r * (T.image (fun x => x % d)).card ≤ d+r := by omega
    have tail : r * T.card ≤ N + r * (N/K) := by
      have c1 := Nat.mul_le_mul_left r cnt
      have c2 := Nat.mul_le_mul_left k res'
      have c3 := Nat.mul_le_mul_left r kK
      nlinarith only [c1,c2,c3,kd]
    have contain : A ⊆ E ∪ insert a T := by
      intro x hx
      by_cases h : f x ≤ K
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
      · have xG : x ∈ G := mem_filter.mpr ⟨hx,by omega⟩
        have xa : a ≤ x := min'_le _ _ xG
        by_cases eq : x = a
        · exact mem_union_right _ (mem_insert.mpr (Or.inl eq))
        · exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hx, by omega⟩)))
    have cA := (card_le_card contain).trans (card_union_le _ _)
    have ci := card_insert_le a T
    have hA : A.card ≤ K + 1 + T.card := by omega
    have total := Nat.mul_le_mul_left r hA
    nlinarith only [total,tail]
  · have subE : A ⊆ E := by
      intro x hx
      apply mem_filter.mpr
      refine ⟨hx, ?_⟩
      by_contra! h
      exact hn ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
    have hc := Nat.mul_le_mul_left r ((card_le_card subE).trans small)
    nlinarith only [hc, Nat.zero_le N, Nat.zero_le r, Nat.zero_le (r * (N/K))]

end OMA.Erdos13Cyclic
end
section
namespace Erdos13ColumnModulo
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem global_of_sparse {r W C : ℕ} (hr : 3 ≤ r) (wpos : 0 < W)
    (shell : ∀ (m : ℕ) (A : Finset ℕ), (∀ a∈A, 0<a ∧ m ≤ a ∧ a ≤ (r+1)*m) → Free r A →
      2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m → W*A.card+m ≤ W*m+C) :
    ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 N → Free r A →
    (2*W*(r+1)*r+1)*A.card ≤ 2*W*(r+1)*N+K := by
  classical
  obtain ⟨D,majority⟩ := Erdos13HalfOccupied.majority_witness (r:=r) (by omega)
  let M := 2*W*(r+1)
  have mpos : 1 ≤ M := by
    change 0 < 2*W*(r+1)
    positivity
  let E := 2*(r*C+W*r*(2*W+1))
  let K := (r+1)*E+(M*r+1)*D
  have rounded (m) (A : Finset ℕ) (sub : A ⊆ Icc 1 ((r+1)*m)) (free : Free r A) :
      (M*r+1)*A.card ≤ M*((r+1)*m)+K := by
    by_cases sp : 2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m
    · let S := A.filter (m≤·)
      let L := A.filter fun a => ¬m≤a
      have sA : S ⊆ A := filter_subset _ _
      have lA : L ⊆ A := filter_subset _ _
      have cap := shell m S (fun a ha => ⟨(mem_Icc.mp (sub (sA ha))).1,
        (mem_filter.mp ha).2,(mem_Icc.mp (sub (sA ha))).2⟩)
        (fun a ha b hb => free a (sA ha) b (fun i => sA (hb i)))
        ((Nat.mul_le_mul_left 2 (card_le_card (inter_subset_inter (Subset.rfl) sA))).trans sp)
      change W*S.card + m ≤ W*m+C at cap
      have low := OMA.Erdos13Cyclic.global_residue_bound (K:=2*W) (by omega : 2≤r) (by omega) L
        (fun a ha => mem_Icc.mpr ⟨(mem_Icc.mp (sub (lA ha))).1, le_of_lt (lt_of_not_ge (mem_filter.mp ha).2)⟩)
        (fun a ha b hb => free a (lA ha) b (fun i => lA (hb i)))
      have part : S.card+L.card=A.card := A.card_filter_add_card_filter_not (m≤·)
      have sc := Nat.mul_le_mul_left r cap
      have lc := Nat.mul_le_mul_left W low
      have rem := Nat.mul_le_mul_left r (Nat.div_mul_le_self m (2*W))
      have joint : 2*W*r*A.card + r*m ≤ 2*W*((r+1)*m)+E := by
        rw [←part]
        dsimp [E]
        nlinarith only [sc,lc,rem]
      have high := Nat.mul_le_mul_left (r+1) joint
      have cover := card_le_card sub
      simp only [Nat.card_Icc,Nat.add_one_sub_one] at cover
      have span : A.card ≤ r*((r+1)*m) := cover.trans
        (by simpa using Nat.mul_le_mul_right ((r+1)*m) (show 1 ≤ r by omega))
      change (2*W*(r+1)*r+1)*A.card ≤ 2*W*(r+1)*((r+1)*m)+K
      dsimp [K]
      nlinarith only [high,span,Nat.zero_le ((M*r+1)*D)]
    · have bd : A.card ≤ m+D := by
        by_contra! big
        obtain ⟨a,ha,b,hb,s⟩ := majority m A sub big (by omega)
        exact free a ha b (fun i => (hb i).1) (fun i => (hb i).2) s
      have h := Nat.mul_le_mul_left (M*r+1) bd
      have s := Nat.mul_le_mul_right m mpos
      dsimp [K]
      nlinarith only [h,s,Nat.zero_le ((r+1)*E)]
  refine ⟨K+M*r,?_⟩
  intro N A sub free
  let m := (N+r)/(r+1)
  have dr := Nat.mod_add_div (N+r) (r+1)
  have rem := Nat.mod_lt (N+r) (show 0<r+1 by omega)
  have ends : N ≤ (r+1)*m ∧ (r+1)*m ≤ N+r := by dsimp [m]; omega
  have out := rounded m A (fun a ha => mem_Icc.mpr ⟨(mem_Icc.mp (sub ha)).1,
    (mem_Icc.mp (sub ha)).2.trans ends.1⟩) free
  have sc := Nat.mul_le_mul_left M ends.2
  rw [Nat.mul_add] at sc
  change (M*r+1)*A.card ≤ M*N+(K+M*r)
  omega

end Erdos13ColumnModulo
end
section
namespace OMA.Erdos13Universal
open Finset FullColumns OMA.Erdos13ManyLayers
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma lift_weight {w W a m e : ℕ} (wp : 0<w) (bigger : w≤W)
    (h : w*a+m ≤ w*m+e) : W*a+m ≤ W*m+(W+1)*e := by
  have one := Nat.mul_le_mul_right e (show 1≤w by omega)
  have cap : a ≤ m+e := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_add]; omega) wp
  have extra := Nat.mul_le_mul_left (W-w) cap
  have z := Nat.sub_add_cancel bigger
  have z₁ := congrArg (fun j : ℕ => j*a) z
  have z₂ := congrArg (fun j : ℕ => j*m) z
  have step := Nat.mul_le_mul_right e (Nat.sub_le W w)
  nlinarith only [extra,z₁,z₂,step,h]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma sqrt_absorb (r m C : ℕ) :
    2*C*(((r+1)*m).sqrt+1) ≤ m+2*C*(2*C*(r+1)+1) := by
  let z := ((r+1)*m).sqrt
  by_cases small : z ≤ 2*C*(r+1)
  · have b := Nat.mul_le_mul_left (2*C) (Nat.add_le_add_right small 1)
    dsimp [z] at b
    omega
  · have sq : z*z ≤ (r+1)*m := Nat.sqrt_le _
    have b := Nat.mul_le_mul_right z (le_of_not_ge small)
    have e : (r+1)*(2*C*z) ≤ (r+1)*m := by nlinarith only [sq,b]
    have h := Nat.le_of_mul_le_mul_left e (by omega : 0<r+1)
    change 2*C*(z+1) ≤ _
    nlinarith only [h,Nat.zero_le (C*C*(r+1))]

end OMA.Erdos13Universal
end
section
namespace OMA.Erdos13Cyclic
open Finset
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem mixed_quotient_witness {r a : ℕ} (hr : 2 ≤ r) (ha : 0 < a)
    (U V : Finset ℕ) (hU : U.Nonempty) (hV : V.Nonempty)
    (missing : (0 : ZMod a) ∉ (U.image (fun n : ℕ => (n : ZMod a))) +
      (r-1) • (V.image (fun n : ℕ => (n : ZMod a)))) :
    ∃ d : ℕ, 0<d ∧ d∣a ∧ (∀ x ∈ U ∩ V, ¬d∣x) ∧
      (U.image (·%d)).card + (r-1)*(V.image (·%d)).card ≤ d+r-2 := by
  classical
  let : NeZero a := ⟨ha.ne'⟩
  let X := U.image (fun n : ℕ => (n : ZMod a))
  let Y := V.image (fun n : ℕ => (n : ZMod a))
  let S := X + (r-1) • Y
  have xne : X.Nonempty := hU.image _
  have yne : Y.Nonempty := hV.image _
  have sne : S.Nonempty := xne.add yne.nsmul
  change (0 : ZMod a) ∉ S at missing
  let H := AddAction.stabilizer (ZMod a) (S : Set (ZMod a))
  let Q := ZMod a ⧸ H
  let p := QuotientAddGroup.mk' H
  let X' := X.image p
  let Y' := Y.image p
  let S' := X' + (r-1) • Y'
  have mapS : S.image p = S' := by
    dsimp [S,S',X',Y']
    rw [Finset.image_add,Finset.image_nsmul]
  have zeroMissing : (0 : Q) ∉ S' := by
    rw [← mapS]
    rintro h
    obtain ⟨y,hy,hyp⟩ := mem_image.mp h
    have neg : -y ∈ H := H.neg_mem ((QuotientAddGroup.eq_zero_iff y).mp hyp)
    have fixed : (-y) +ᵥ S = S := by
      apply Finset.coe_inj.mp
      rw [Finset.coe_vadd_finset]
      exact AddAction.mem_stabilizer_iff.mp neg
    have h0 := vadd_mem_vadd_finset (a := -y) hy
    rw [fixed] at h0
    exact missing (by simpa [vadd_eq_add] using h0)
  have aper : S'.addStab = {0} := by
    ext q
    rw [← mapS,mem_singleton]
    exact quotient_periods S sne q
  let W := (r-1) • Y'
  have xne' : X'.Nonempty := xne.image _
  have yne' : Y'.Nonempty := yne.image _
  have perW : W.addStab ⊆ S'.addStab := by
    rw [show S'=W+X' from add_comm _ _]
    exact subset_addStab_add_left xne'
  have perCard : W.addStab.card ≤ 1 := by
    simpa [aper] using card_le_card perW
  have iter := Finset.card_nsmul_bound (r := r-1) (by omega) Y' yne'
  change (r-1)*Y'.card ≤ W.card+(r-1-1)*W.addStab.card at iter
  have correction := Nat.mul_le_mul_left (r-1-1) perCard
  have kn := Finset.add_kneser X' W
  change (X'+S'.addStab).card+(W+S'.addStab).card ≤ S'.card+S'.addStab.card at kn
  rw [aper] at kn
  have simple : X'.card+W.card ≤ S'.card+1 := by simpa using kn
  let g : Q := p 1
  let d := addOrderOf g
  have gen (n : ℕ) : p (n : ZMod a) = n • g := by
    change p (n : ZMod a) = n • p 1
    rw [← map_nsmul]
    simp [nsmul_eq_mul]
  let : Fintype Q := Fintype.ofFinite _
  have hd : d = Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card]
    apply addOrderOf_eq_card_of_forall_mem_zmultiples
    intro z
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective H z
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨(y.val : ℤ),?_⟩
    rw [natCast_zsmul]
    change y.val • g = p y
    rw [←gen, ZMod.natCast_zmod_val]
  have translate (T : Finset ℕ) :
      (T.image (·%d)).card = ((T.image (fun n : ℕ => (n : ZMod a))).image p).card := by
    have conv (n : ℕ) : (n % d) • g = p (n : ZMod a) :=
      (nsmul_eq_nsmul_iff_modEq.mpr (Nat.mod_modEq n d)).trans (gen n).symm
    have eq : (T.image (·%d)).image (fun i => i • g) =
        (T.image (fun n : ℕ => (n : ZMod a))).image p := by
      rw [Finset.image_image,Finset.image_image]
      exact Finset.image_congr fun n _ => conv n
    have inj : (↑(T.image (·%d)) : Set ℕ).InjOn (fun i => i • g) := by
      intro x hx y hy h
      obtain ⟨m,_,rfl⟩ := mem_image.mp hx
      obtain ⟨n,_,rfl⟩ := mem_image.mp hy
      have modEq := nsmul_eq_nsmul_iff_modEq.mp h
      change m % d % d = n % d % d at modEq
      simpa only [Nat.mod_mod] using modEq
    exact (Finset.card_image_of_injOn inj).symm.trans (congrArg Finset.card eq)
  have proper := Finset.card_lt_univ_of_notMem zeroMissing
  refine ⟨d,hd ▸ Fintype.card_pos,?_,?_,?_⟩
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    simpa using (gen a).symm
  · intro n hn dvd
    have z := (gen n).trans (addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd)
    have x : p (n : ZMod a) ∈ X' := mem_image_of_mem _ (mem_image_of_mem _ (mem_inter.mp hn).1)
    have y : p (n : ZMod a) ∈ Y' := mem_image_of_mem _ (mem_image_of_mem _ (mem_inter.mp hn).2)
    rw [z] at x y
    have w : ((r-1) • (0:Q)) ∈ W := nsmul_mem_nsmul (n := r-1) y
    exact zeroMissing (by simpa using Finset.add_mem_add x w)
  · rw [translate U, translate V]
    change X'.card+(r-1)*Y'.card ≤ d+r-2
    simp only [Nat.mul_one] at correction
    omega

end OMA.Erdos13Cyclic
end
section
namespace FullColumns
open Finset
open scoped Pointwise
def Limited (r : ℕ) (P : Finset ℕ) : Prop :=
  ∀ u ∈ P, ∀ b : Fin r → ℕ, (∀ i, b i ∈ P) → (∀ i, u < b i) →
    ∀ k ≤ r*r, (∑ i, b i) ≠ k*u

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma limited_of_free {r : ℕ} {P : Finset ℕ} (h : Free r P) : Limited r P := by
  intro u hu b hb lt k _ eqn
  exact h u hu b hb lt ⟨k,by simpa [Nat.mul_comm] using eqn⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma limited_lifts {r a : ℕ} {A P : Finset ℕ} (hr : 0<r)
    (lifts : ∀ x ∈ P, ∀ j ∈ Icc 1 r, j*a+x ∈ A) (lim : Limited r A) :
    Limited r P := by
  intro u hu b hb lt k cap eqn
  have lower : r*u < ∑ i, b i := by
    let i : Fin r := ⟨0,hr⟩
    have h := sum_lt_sum (s := (univ : Finset (Fin r))) (f := fun _ => u) (g := b)
      (fun j _ => (lt j).le) ⟨i,mem_univ _,lt i⟩
    simpa using h
  rw [eqn] at lower
  have rk : r ≤ k := (Nat.lt_of_mul_lt_mul_right lower).le
  have capacity : k-r ≤ r*(r-1) := by rw [Nat.mul_sub,Nat.mul_one]; omega
  obtain ⟨t,ht,hs⟩ := allocate r (r-1) (k-r) capacity
  let b' (i : Fin r) := (t i+1)*a+b i
  have pivot : a+u ∈ A := by simpa using lifts u hu 1 (mem_Icc.mpr ⟨le_rfl,hr⟩)
  refine lim (a+u) pivot b' ?_ ?_ k cap ?_
  · intro i
    exact lifts _ (hb i) _ (mem_Icc.mpr ⟨by omega,by have := ht i; omega⟩)
  · intro i
    dsimp [b']
    rw [Nat.succ_mul]
    have := lt i
    omega
  · simp only [b',sum_add_distrib,←sum_mul,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,Nat.mul_one,hs,eqn]
    rw [Nat.sub_add_cancel rk]
    ring

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma limited_complete {r a : ℕ} {A S : Finset ℕ} (hr : 0<r) (inc : S ⊆ A)
    (lim : Limited r A) : Limited r (complete S a r) :=
  limited_lifts hr (fun _ hx j hj => inc ((mem_filter.mp hx).2 j hj)) lim

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma limited_free_shell {r D : ℕ} {P Q : Finset ℕ} (inc : Q ⊆ P)
    (upper : ∀ b ∈ Q, b ≤ D) (wide : ∀ u ∈ Q, r*D < (r*r+1)*u)
    (lim : Limited r P) : Free r Q := by
  intro u hu b hb lt div
  obtain ⟨k,hk⟩ := div
  have bsum : ∑ i, b i ≤ r*D := by
    simpa using sum_le_sum (s := (univ : Finset (Fin r))) (f := b) (g := fun _ => D)
      (fun i _ => upper _ (hb i))
  have e : ∑ i, b i = k*u := by simpa only [mul_comm u k] using hk
  have num : k*u < (r*r+1)*u := e ▸ bsum.trans_lt (wide u hu)
  exact lim u (inc hu) b (fun i => inc (hb i)) lt k (by have := Nat.lt_of_mul_lt_mul_right num; omega) e

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private lemma limited_mixed_aux {u n : ℕ} {P T V : Finset ℕ} (hu : u ∈ P)
    (ti : ∀ b ∈ T, b ∈ P ∧ u<b) (vi : ∀ b ∈ V, b ∈ P ∧ u<b)
    (bound : ∀ x ∈ T, ∀ b : Fin n → ℕ, (∀ i,b i ∈ V) →
      x+(∑ i,b i) < ((n+1)*(n+1)+1)*u) (lim : Limited (n+1) P) :
    (0 : ZMod u) ∉ T.image (fun x : ℕ => (x : ZMod u)) +
      n • V.image (fun x : ℕ => (x : ZMod u)) := by
  classical
  intro h
  obtain ⟨w,hw,y,hy,eqn⟩ := mem_add.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨f,hf⟩ := Finset.mem_nsmul.mp hy
  have pre (i : Fin n) : ∃ b ∈ V, (b : ZMod u) = (f i : ZMod u) := mem_image.mp (f i).property
  choose b hb he using pre
  have d : u ∣ x+∑ i,b i := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_sum]
    simpa only [he,←List.sum_ofFn,hf] using eqn
  obtain ⟨k,hk⟩ := d
  have e : x+∑ i,b i = k*u := by simpa only [mul_comm u k] using hk
  have small := bound x hx b hb
  rw [e] at small
  have cap : k ≤ (n+1)*(n+1) := by have := Nat.lt_of_mul_lt_mul_right small; omega
  apply lim u hu (Fin.cons x b)
    (Fin.forall_fin_succ.mpr ⟨by simpa using (ti x hx).1,by simpa using fun i => (vi _ (hb i)).1⟩)
    (Fin.forall_fin_succ.mpr ⟨by simpa using (ti x hx).2,by simpa using fun i => (vi _ (hb i)).2⟩) k cap
  simpa [Fin.sum_univ_succ] using e

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma limited_mixed {r D u : ℕ} {P : Finset ℕ} (hr : 3≤r) (hu : u∈P)
    (_hu0 : 0<u) (cap : D≤(r+1)*u) (within : ∀ b∈P,b≤D) (lim : Limited r P) :
    let S := P.filter (u<·)
    let S1 := S.filter (·<2*u)
    let Sm := S.filter (·<r*u)
    let cast := fun x : ℕ => (x : ZMod u)
    (0 : ZMod u) ∉ S1.image cast + (r-1) • S.image cast ∧
      (0 : ZMod u) ∉ S.image cast + (r-1) • Sm.image cast := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  dsimp only
  simp only [Nat.succ_sub_one]
  constructor
  · apply limited_mixed_aux hu (fun x hx => mem_filter.mp (mem_filter.mp hx).1)
      (fun x hx => mem_filter.mp hx) _ lim
    intro x hx b hb
    have xu := (mem_filter.mp hx).2
    have bs : ∑ i,b i ≤ n*D := by
      simpa using sum_le_sum (s := (univ : Finset (Fin n))) (f := b) (g := fun _ => D)
        (fun i _ => within _ (mem_filter.mp (hb i)).1)
    have up := Nat.mul_le_mul_left n cap
    nlinarith only [xu,bs,up]
  · apply limited_mixed_aux hu (fun x hx => mem_filter.mp hx)
      (fun x hx => mem_filter.mp (mem_filter.mp hx).1) _ lim
    intro x hx b hb
    have xu := within _ (mem_filter.mp hx).1
    have bs : ∑ i,b i < n*((n+1)*u) := by
      let i : Fin n := ⟨0,by omega⟩
      simpa using sum_lt_sum (s := (univ : Finset (Fin n))) (f := b) (g := fun _ => (n+1)*u)
        (fun j _ => (mem_filter.mp (hb j)).2.le) ⟨i,mem_univ _,(mem_filter.mp (hb i)).2⟩
    nlinarith only [xu,bs,cap]

end FullColumns
end
section
namespace OMA.Erdos13Cyclic
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem mixed_pivot_witnesses {r D u : ℕ} {P : Finset ℕ}
    (hr : 3 ≤ r) (hu : u ∈ P) (pos : 0<u) (cap : D≤(r+1)*u)
    (within : ∀ b ∈ P, b≤D) (lim : Limited r P)
    (near : ((P.filter (u<·)).filter (·<2*u)).Nonempty) :
    let S := P.filter (u<·)
    let S1 := S.filter (·<2*u)
    let Sm := S.filter (·<r*u)
    ∃ d e : ℕ, 0<d ∧ d∣u ∧ 0<e ∧ e∣u ∧
      (∀ b ∈ P, u<b → b<2*u → ¬d∣b) ∧ (∀ b ∈ P, u<b → b<2*u → ¬e∣b) ∧
      (S1.image (·%d)).card + (r-1)*(S.image (·%d)).card ≤ d+r-2 ∧
      (S.image (·%e)).card + (r-1)*(Sm.image (·%e)).card ≤ e+r-2 := by
  classical
  let S := P.filter (u<·)
  let S1 := S.filter (·<2*u)
  let Sm := S.filter (·<r*u)
  have sn : S1.Nonempty := near
  have incS : S1 ⊆ S := filter_subset _ _
  have ru := Nat.mul_le_mul_right u (show 2 ≤ r by omega)
  have incM : S1 ⊆ Sm := by
    intro b hb
    have h := mem_filter.mp hb
    exact mem_filter.mpr ⟨h.1,lt_of_lt_of_le h.2 ru⟩
  have missing := limited_mixed hr hu pos cap within lim
  obtain ⟨d,dp,du,dex,dcount⟩ :=
    mixed_quotient_witness (by omega : 2≤r) pos S1 S sn (sn.mono incS) missing.1
  obtain ⟨e,ep,eu,eex,ecount⟩ :=
    mixed_quotient_witness (by omega : 2≤r) pos S Sm (sn.mono incS) (sn.mono incM) missing.2
  have low (b) (hb : b∈P) (lt : u<b) (small : b<2*u) : b ∈ S1 :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hb,lt⟩,small⟩
  dsimp only
  refine ⟨d,e,dp,du,ep,eu,?_,?_,dcount,ecount⟩
  · intro b hb later small
    have mem := low b hb later small
    exact dex b (mem_inter.mpr ⟨mem,incS mem⟩)
  · intro b hb later small
    have mem := low b hb later small
    exact eex b (mem_inter.mpr ⟨incS mem,incM mem⟩)

end OMA.Erdos13Cyclic
namespace OMA.Erdos13Mixed
open Finset
def Pair (r D u : ℕ) (P : Finset ℕ) : Prop :=
  let S := P.filter (u<·)
  let S1 := S.filter (·<2*u)
  let Sm := S.filter (·<r*u)
  ∃ d e : ℕ, D.sqrt < d ∧ d∣u ∧ D.sqrt < e ∧ e∣u ∧
    (S1.image (·%d)).card+(r-1)*(S.image (·%d)).card ≤ d+r-2 ∧
    (S.image (·%e)).card+(r-1)*(Sm.image (·%e)).card ≤ e+r-2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pair_or_small {r D u : ℕ} {P : Finset ℕ} (hr : 3≤r) (hu : u∈P) (hu0 : 0<u)
    (cap : D≤(r+1)*u) (within : ∀ b ∈ P, b≤D) (lim : FullColumns.Limited r P)
    (hne : ((P.filter (u<·)).filter (·<2*u)).Nonempty) :
    Pair r D u P ∨ ∃ d, 0<d ∧ d≤D.sqrt ∧ d∣u ∧ ∀ v∈P, u<v → v<2*u → ¬d∣v := by
  obtain ⟨d,e,dp,du,ep,eu,dex,eex,dcount,ecount⟩ :=
    OMA.Erdos13Cyclic.mixed_pivot_witnesses hr hu hu0 cap within lim hne
  by_cases ds : d≤D.sqrt
  · exact Or.inr ⟨d,dp,ds,du,dex⟩
  by_cases es : e≤D.sqrt
  · exact Or.inr ⟨e,ep,es,eu,eex⟩
  exact Or.inl ⟨d,e,by omega,du,by omega,eu,dcount,ecount⟩

end OMA.Erdos13Mixed
end
section
namespace OMA.Erdos13MixedRows
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma card_one_fiber {B : Finset ℕ} {r u x : ℕ} (hr : 3 ≤ r)
    (layer : ∀ b ∈ B, b/u ∈ Icc 1 r) (hu : 0<u) (hx : x ∈ B.image (·%u)) :
    (r+1)*(B.filter (fun b => b%u=x)).card ≤
      (if x ∈ (B.filter (·<2*u)).image (·%u) then 1 else 0) +
      (r-1)^2*(if x ∈ (B.filter (·<r*u)).image (·%u) then 1 else 0) +
      (2*r-2) + r*(if x ∈ complete B u r then 1 else 0) := by
  classical
  let F := B.filter (fun b => b%u=x)
  let T := (Icc 1 r).filter fun i => i*u+x ∈ B
  have ix : x<u := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact Nat.mod_lt _ hu
  have inj : (↑F : Set ℕ).InjOn (·/u) := by
    intro j hj k hk h
    change j/u=k/u at h
    have hj0 := Nat.div_add_mod j u
    have hk0 := Nat.div_add_mod k u
    have jm := (mem_filter.mp hj).2
    have km := (mem_filter.mp hk).2
    rw [h,jm] at hj0
    rw [km] at hk0
    omega
  have injB : F.card ≤ T.card := by
    apply card_le_card_of_injOn (·/u) _ inj
    intro y hy
    obtain ⟨yb,ym⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨layer y yb,by rwa [←ym,Nat.div_add_mod']⟩
  have ht : T ⊆ Icc 1 r := filter_subset _ _
  have hc : (Icc 1 r).card=r := by simp
  have cap : F.card ≤ r := injB.trans (hc ▸ card_le_card ht)
  have ar : (r-1+1)=r := by omega
  have ar2 := congrArg (fun z : ℕ => z*z) ar
  have ar3 : 2*r-2+2 = 2*r := by omega
  change (r+1)*F.card ≤ _
  by_cases full : x ∈ complete B u r
  · have occ := (mem_filter.mp full).2 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    simp only [one_mul] at occ
    have modd : (u+x)%u=x := by simp [Nat.mod_eq_of_lt ix]
    have inc : x∈(B.filter (·<2*u)).image (·%u) :=
      mem_image.mpr ⟨u+x,mem_filter.mpr ⟨occ,by omega⟩,modd⟩
    have rmul := Nat.mul_le_mul_right u hr
    have inm : x∈(B.filter (·<r*u)).image (·%u) :=
      mem_image.mpr ⟨u+x,mem_filter.mpr ⟨occ,by omega⟩,modd⟩
    rw [if_pos full,if_pos inc,if_pos inm]
    have h := Nat.mul_le_mul_left (r+1) cap
    nlinarith only [h,ar2,ar3,ar]
  have notT : T ≠ Icc 1 r := by
    intro heq
    apply full
    refine mem_filter.mpr ⟨hx,fun i hi => ?_⟩
    rw [←heq] at hi
    exact (mem_filter.mp hi).2
  have cc := (card_lt_card (ssubset_of_subset_of_ne ht notT))
  rw [hc] at cc
  have short : F.card ≤ r-1 := by omega
  rw [if_neg full,Nat.mul_zero,Nat.add_zero]
  by_cases middle : x∈(B.filter (·<r*u)).image (·%u)
  · rw [if_pos middle,Nat.mul_one]
    have h := Nat.mul_le_mul_left (r+1) short
    have q := Nat.zero_le (if x ∈ (B.filter (·<2*u)).image (·%u) then 1 else 0)
    have ar4 := congrArg (fun n : ℕ => n*(r-1)) ar
    nlinarith only [h,ar2,ar3,ar,ar4,q]
  rw [if_neg middle,Nat.mul_zero,Nat.add_zero]
  have last (b) (hb : b∈F) : b/u=r := by
    have f := mem_filter.mp hb
    have hl := (mem_Icc.mp (layer b f.1)).2
    by_contra! ne
    have low : b < r*u := (Nat.div_lt_iff_lt_mul hu).mp (by omega)
    exact middle (mem_image.mpr ⟨b,mem_filter.mpr ⟨f.1,low⟩,f.2⟩)
  have sing : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hcc
    exact inj hb hcc ((last b hb).trans (last c hcc).symm)
  have hh := Nat.mul_le_mul_left (r+1) sing
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma mixed_rows_count {B : Finset ℕ} {r u : ℕ} (hr : 3 ≤ r) (hu : 0<u)
    (layer : ∀ b ∈ B, b/u ∈ Icc 1 r) :
    (r+1)*B.card ≤ ((B.filter (·<2*u)).image (·%u)).card +
      (r-1)^2*((B.filter (·<r*u)).image (·%u)).card +
      (2*r-2)*(B.image (·%u)).card + r*(complete B u r).card := by
  classical
  let R := B.image (·%u)
  have lo : (B.filter (·<2*u)).image (·%u) ⊆ R := image_subset_image (filter_subset _ _)
  have mi : (B.filter (·<r*u)).image (·%u) ⊆ R := image_subset_image (filter_subset _ _)
  have cc : complete B u r ⊆ R := filter_subset _ _
  have sum := sum_le_sum (s := R) (fun x hx => card_one_fiber hr layer hu hx)
  simp only [sum_add_distrib,←mul_sum,sum_ite_mem,inter_eq_right.mpr lo,
    inter_eq_right.mpr mi,inter_eq_right.mpr cc,sum_const,nsmul_eq_mul,mul_one] at sum
  have part : ∑ x ∈ R, (B.filter (fun b => b%u=x)).card = B.card := (card_eq_sum_card_image _ _).symm
  rw [part] at sum
  simpa [Nat.mul_comm] using sum

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma lift_mixed_size (U V : Finset ℕ) {r D u d : ℕ} (hu : 0<u) (ud : u ≤ D)
    (div : d ∣ u) (big : D.sqrt < d)
    (size : (U.image (·%d)).card + (r-1)*(V.image (·%d)).card ≤ d+r-2) :
    (U.image (·%u)).card + (r-1)*(V.image (·%u)).card ≤ u+r*D.sqrt := by
  have pos : 0<d := by omega
  have liftU := OMA.Erdos13Cyclic.count_residue_fibers U hu pos div
  have liftV := Nat.mul_le_mul_left (r-1) (OMA.Erdos13Cyclic.count_residue_fibers V hu pos div)
  have ef := Nat.mul_le_mul_left (u/d) (show (U.image (·%d)).card + (r-1)*(V.image (·%d)).card ≤ d+r by omega)
  have cost : u/d ≤ D.sqrt := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have hi := Nat.lt_succ_sqrt D
    have h := Nat.mul_le_mul_left (D.sqrt+1) big
    exact lt_of_le_of_lt ud (lt_of_lt_of_le hi h)
  have ec := Nat.mul_le_mul_right r cost
  have exactD := Nat.div_mul_cancel div
  nlinarith only [liftU,liftV,ef,ec,exactD]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma good_pivot {r u d e D : ℕ} (hr : 3 ≤ r) (hu : 0 < u) (ud : r*u ≤ D)
    (B : Finset ℕ) (layer : ∀ b ∈ B, b/u ∈ Icc 1 r)
    (dd : d ∣ u) (ed : e ∣ u) (dbig : D.sqrt<d) (ebig : D.sqrt<e)
    (s₁ : ((B.filter (·<2*u)).image (·%d)).card +
      (r-1)*(B.image (·%d)).card ≤ d+r-2)
    (s₂ : (B.image (·%e)).card +
      (r-1)*((B.filter (·<r*u)).image (·%e)).card ≤ e+r-2) :
    (r+1)*B.card+(D-r*u) ≤ D+r*(complete B u r).card + r*r*D.sqrt := by
  have ud' := (Nat.le_mul_of_pos_left u (by omega : 0<r)).trans ud
  have h1 := lift_mixed_size _ _ hu ud' dd dbig s₁
  have h2 := Nat.mul_le_mul_left (r-1) (lift_mixed_size _ _ hu ud' ed ebig s₂)
  have count := mixed_rows_count hr hu layer
  have ar : r-1+1=r := by omega
  have ar2 : 2*r-2=2*(r-1) := by omega
  have ez := congrArg (fun z : ℕ => z*(B.image (·%u)).card) ar2
  have eu := congrArg (fun z : ℕ => z*u) ar
  have ec := congrArg (fun z : ℕ => z*(r*D.sqrt)) ar
  nlinarith only [h1,h2,count,ez,eu,ec,Nat.sub_add_cancel ud]

end OMA.Erdos13MixedRows
end
section
namespace OMA.Erdos13Mixed
open Finset FullColumns
private def Output (r D E : ℕ) (B : Finset ℕ) : Prop :=
  ∃ w ≤ D/(r+1), ∃ C : Finset ℕ, C ⊆ Icc 1 w ∧ Limited r C ∧
    (r+1)*B.card+w ≤ D+r*C.card+E*D.sqrt

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private lemma clear {r D E : ℕ} {B : Finset ℕ} (bound : (r+1)*B.card≤D+E*D.sqrt) :
    Output r D E B :=
  ⟨0,Nat.zero_le _,∅,empty_subset _,by intro x hx; simp at hx,by simpa using bound⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private lemma pivot_output {r D u K : ℕ} {P : Finset ℕ} (hr : 3≤r)
    (shell : Erdos13ManyLayers.Shell r r K) (hD : 0<D) (sub : P ⊆ Icc 1 D)
    (lim : Limited r P) (hu : u∈P) (high : D/(r+1)<u) :
    Output r D (K+r*r) (P.filter (u<·)) ∨
      (r*u<D ∧ ∃ d, 0<d ∧ d≤D.sqrt ∧ d∣u ∧ ∀ v∈P, u<v → v<2*u → ¬d∣v) := by
  classical
  let B := P.filter (u<·)
  have bound : D < (r+1)*u := by
    simpa [mul_comm] using (Nat.div_lt_iff_lt_mul (by omega : 0<r+1)).mp high
  have u0 := (mem_Icc.mp (sub hu)).1
  have sq : 0<D.sqrt := Nat.sqrt_pos.mpr hD
  have within (x) (hx : x∈P) := (mem_Icc.mp (sub hx)).2
  have easy (band : ∀ b∈B,D≤r*b) : Output r D (K+r*r) B := by
    have inc : B⊆P := filter_subset _ _
    have bsub (b) (hb : b∈B) := mem_Icc.mp (sub (inc hb))
    have f := limited_free_shell inc (fun b hb => (bsub b hb).2) (fun b hb => by
      have h := Nat.mul_le_mul_left r (band b hb)
      rw [Nat.add_mul,one_mul,←Nat.mul_assoc] at *
      have pos := (bsub b hb).1
      omega) lim
    have h := shell D B (fun b hb => ⟨(bsub b hb).1,band b hb,(bsub b hb).2⟩) f
    apply clear
    have cost := Nat.le_mul_of_pos_right (K+r*r) sq
    omega
  by_cases already : D≤r*u
  · exact Or.inl (easy (fun b hb => already.trans (Nat.mul_le_mul_left _ (mem_filter.mp hb).2.le)))
  by_cases near : (B.filter (·<2*u)).Nonempty
  · rcases pair_or_small hr hu u0 bound.le within lim near with big|small
    · obtain ⟨d,e,db,dv,eb,ev,w₁,w₂⟩ := big
      have layer (b) (hb : b∈B) : b/u∈Icc 1 r := by
        have h := mem_filter.mp hb
        have bl := within _ h.1
        apply mem_Icc.mpr
        constructor
        · exact (Nat.le_div_iff_mul_le u0).mpr (by simpa using h.2.le)
        · have hdiv := (Nat.div_lt_iff_lt_mul u0).mpr (lt_of_le_of_lt bl bound)
          omega
      have comb := Erdos13MixedRows.good_pivot hr u0 (by omega : r*u≤D) B layer dv ev db eb w₁ w₂
      let C := complete B u r
      have memC (x) (hx : x∈C) : x∈Icc 1 (D-r*u) := by
        have lifts := (mem_filter.mp hx).2
        have lo := mem_filter.mp (lifts 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩))
        have hi := within _ (mem_filter.mp (lifts r (mem_Icc.mpr ⟨by omega,le_rfl⟩))).1
        simp only [one_mul] at lo
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      have wbound : D-r*u ≤ D/(r+1) := by
        apply (Nat.le_div_iff_mul_le (by omega : 0<r+1)).mpr
        have wu : D-r*u ≤ u := by rw [Nat.add_mul,one_mul] at bound; omega
        have a := Nat.mul_le_mul_right r wu
        rw [Nat.mul_add,Nat.mul_one]
        nlinarith only [a,Nat.sub_add_cancel (by omega : r*u≤D)]
      refine Or.inl ⟨_,wbound,C,fun _ hx => memC _ hx,limited_complete (by omega) (filter_subset _ _) lim,?_⟩
      change (r+1)*B.card+(D-r*u) ≤ D+r*(complete B u r).card+(K+r*r)*D.sqrt
      exact comb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right D.sqrt (by omega : r*r≤K+r*r)) _)
    · exact Or.inr ⟨by omega,small⟩
  · left
    apply easy
    intro b hb
    have blo : 2*u ≤ b := by
      by_contra! hn
      exact near ⟨b,mem_filter.mpr ⟨hb,hn⟩⟩
    have h := Nat.mul_le_mul_left r blo
    have ru := Nat.mul_le_mul_right u (show r+1≤2*r by omega)
    nlinarith only [bound,h,ru]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem mixed_annulus (r : ℕ) (hr : 3≤r) : ∃ E : ℕ, ∀ D : ℕ, 0<D → ∀ P : Finset ℕ,
    P ⊆ Icc 1 D → Limited r P → ∃ w≤D/(r+1), ∃ C : Finset ℕ, C ⊆ Icc 1 w ∧
      Limited r C ∧ (r+1)*(P.filter (D/(r+1)<·)).card+w ≤ D+r*C.card+E*D.sqrt := by
  classical
  obtain ⟨K,shell⟩ := Erdos13ManyLayers.shell_to_arity r hr
  let E := K+r*r
  refine ⟨E+2*(r+1),?_⟩
  intro D hD P sub lim
  let A := P.filter (D/(r+1)<·)
  let good (u : ℕ) := Output r D E (P.filter (u<·))
  let T := A.filter good
  let F := A.filter (fun u => ¬good u)
  have sq : 0<D.sqrt := Nat.sqrt_pos.mpr hD
  have loc {u} (hu : u∈F) := pivot_output hr shell hD sub lim
    (mem_filter.mp (mem_filter.mp hu).1).1 (mem_filter.mp (mem_filter.mp hu).1).2
  have data (u) (hu : u∈F) : r*u<D ∧ ∃ d, 0<d ∧ d≤D.sqrt ∧ d∣u ∧
      ∀ v∈P,u<v → v<2*u → ¬d∣v := (loc hu).resolve_left (mem_filter.mp hu).2
  choose d dp dt dv avoid using fun u : F => (data u u.property).2
  have distinct (u v : F) (lt : u.val<v.val) : d u ≠ d v := by
    intro eqn
    have hu := mem_filter.mp (mem_filter.mp u.property).1
    have hv := mem_filter.mp (mem_filter.mp v.property).1
    have low := (Nat.div_lt_iff_lt_mul (by omega : 0<r+1)).mp hu.2
    have hi := (data v v.property).1
    have short : v.val<2*u.val := by
      by_contra! big
      have h := Nat.mul_le_mul_left r big
      have z := Nat.mul_le_mul_left u.val (show r+1≤2*r by omega)
      nlinarith only [h,z,low,hi]
    exact avoid u v hv.1 lt short (eqn ▸ dv v)
  have inj : Function.Injective d := by
    intro u v eqn
    apply Subtype.ext
    rcases lt_trichotomy u.val v.val with h|h|h
    · exact (distinct u v h eqn).elim
    · exact h
    · exact (distinct v u h eqn.symm).elim
  have cost : F.card ≤ D.sqrt := by
    have h := Fintype.card_le_of_injective (fun u : F => (⟨d u,mem_Icc.mpr ⟨dp u,dt u⟩⟩ :
      {n // n∈Icc 1 D.sqrt})) (fun _ _ e => inj (congrArg Subtype.val e))
    simpa using h
  have part : T.card+F.card=A.card := A.card_filter_add_card_filter_not good
  have fee := Nat.mul_le_mul_left (r+1) cost
  by_cases ex : T.Nonempty
  · let u := T.min' ex
    have hu := T.min'_mem ex
    have gout : good u := (mem_filter.mp hu).2
    obtain ⟨w,hw,C,hc,cl,est⟩ := gout
    have inc : T ⊆ insert u (P.filter (u<·)) := by
      intro x hx
      have low : u≤x := T.min'_le x hx
      rcases eq_or_lt_of_le low with h|h
      · exact mem_insert.mpr (Or.inl h.symm)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,h⟩))
    have sz := (card_le_card inc).trans (card_insert_le _ _)
    have big := Nat.mul_le_mul_left (r+1) sz
    have cover := congrArg (fun z => (r+1)*z) part
    have one := Nat.le_mul_of_pos_right (r+1) sq
    refine ⟨w,hw,C,hc,cl,?_⟩
    change (r+1)*A.card+w≤D+r*C.card+(E+2*(r+1))*D.sqrt
    nlinarith only [big,fee,cover,one,est]
  · have emp := not_nonempty_iff_eq_empty.mp ex
    rw [emp,card_empty,zero_add] at part
    apply clear
    change (r+1)*A.card≤D+(E+2*(r+1))*D.sqrt
    rw [←part]
    nlinarith only [fee,Nat.zero_le (E*D.sqrt),Nat.zero_le ((r+1)*D.sqrt),Nat.zero_le D]

end OMA.Erdos13Mixed
end
section
namespace OMA.Erdos13MixedRows
open Finset FullColumns
def AnnulusStep (r E : ℕ) : Prop :=
  ∀ (D : ℕ), 0<D → ∀ (P : Finset ℕ), P ⊆ Icc 1 D → Limited r P →
    ∃ w ≤ D/(r+1), ∃ C : Finset ℕ, C ⊆ Icc 1 w ∧ Limited r C ∧
      (r+1)*(P.filter (D/(r+1)<·)).card + w ≤ D+r*C.card+E*D.sqrt

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma limited_sqrt_of_step {r E : ℕ} (hr : 3≤r) (step : AnnulusStep r E) :
    ∀ (D : ℕ) (P : Finset ℕ), P ⊆ Icc 1 D → Limited r P →
      r*P.card ≤ D + (2*r*E)*D.sqrt := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro P sub lim
    by_cases dz : D=0
    · subst D
      have emp : P=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have := mem_Icc.mp (sub hx)
        omega
      simp [emp]
    let t := D/(r+1)
    let A := P.filter (fun x => ¬t<x)
    let B := P.filter (t<·)
    have dp : 0<D := by omega
    have tt : (r+1)*t ≤ D := by simpa [t,Nat.mul_comm] using Nat.div_mul_le_self D (r+1)
    have ts : t<D := Nat.div_lt_self dp (by omega)
    have subA : A ⊆ Icc 1 t := by
      intro x hx
      have h := mem_filter.mp hx
      have lo := (mem_Icc.mp (sub h.1)).1
      exact mem_Icc.mpr ⟨lo,by omega⟩
    have anc : A ⊆ P := filter_subset _ _
    have limA : Limited r A := fun x hx b hb lt => lim x (anc hx) b (fun i => anc (hb i)) lt
    have low := ih t ts A subA limA
    obtain ⟨w,wt,C,subC,limC,high⟩ := step D dp P sub lim
    change w≤t at wt
    change (r+1)*B.card+w ≤ D+r*C.card+E*D.sqrt at high
    have inner := ih w (wt.trans_lt ts) C subC limC
    have sw : w.sqrt ≤ t.sqrt := Nat.sqrt_le_sqrt wt
    have st : 2*t.sqrt ≤ D.sqrt := by
      apply Nat.le_sqrt.mpr
      have s := Nat.sqrt_le t
      have h := Nat.mul_le_mul_left 4 s
      have j := Nat.mul_le_mul_right t (show 4 ≤ r+1 by omega)
      nlinarith only [h,j,tt]
    have part : B.card+A.card=P.card := P.card_filter_add_card_filter_not (t<·)
    have eB := Nat.mul_le_mul_left r (show (r+1)*B.card ≤ D+(2*r*E)*w.sqrt+E*D.sqrt by omega)
    have eA := Nat.mul_le_mul_left (r+1) low
    have e1 := Nat.mul_le_mul_left (r*(2*r*E)) sw
    have e2 := Nat.mul_le_mul_left ((2*r+1)*(r*E)) st
    have total := congrArg (fun k : ℕ => (r+1)*r*k) part
    have fin : (r+1)*(r*P.card) ≤ (r+1)*(D+(2*r*E)*D.sqrt) := by
      nlinarith only [tt,eB,eA,e1,e2,total]
    exact Nat.le_of_mul_le_mul_left fin (by omega)

end OMA.Erdos13MixedRows
end
section
namespace OMA.Erdos13Mixed
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem limited_sqrt_bound (r : ℕ) (hr : 3 ≤ r) :
    ∃ K, ∀ D (P : Finset ℕ), P ⊆ Icc 1 D → Limited r P →
      r*P.card ≤ D + K*D.sqrt := by
  obtain ⟨E,step⟩ := mixed_annulus r hr
  exact ⟨2*r*E,OMA.Erdos13MixedRows.limited_sqrt_of_step hr step⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem complete_sqrt_bound (r : ℕ) (hr : 3 ≤ r) :
    ∃ K, ∀ (D a : ℕ) (S A : Finset ℕ), S ⊆ A → Free r A →
      complete S a r ⊆ Icc 1 D → r*(complete S a r).card ≤ D + K*D.sqrt := by
  obtain ⟨K,h⟩ := limited_sqrt_bound r hr
  exact ⟨K,fun D a S A inc free sub => h D _ sub
    (limited_complete (by omega) inc (limited_of_free free))⟩

end OMA.Erdos13Mixed
end
section
namespace Erdos13NoThreeMultiples
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma paired_residues (D : Finset ℕ) {q : ℕ} (cop : (3:ℕ).Coprime q)
    (avoid : ∀ b ∈ D, ¬3 ∣ b) :
    (D.image (·%(3*q))).card ≤ 2*(D.image (·%q)).card := by
  classical
  let R := D.image (·%q)
  have h := card_le_card_of_injOn (s := D.image (·%(3*q))) (t := Icc 1 2 ×ˢ R)
    (fun b => (b%3,b%q)) (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      have hzero : b%3 ≠ 0 := fun h => avoid b hb (Nat.dvd_of_mod_eq_zero h)
      have l := Nat.mod_lt b (by decide : 0<3)
      change (b%(3*q)%3, b%(3*q)%q) ∈ Icc 1 2 ×ˢ R
      rw [Nat.mod_mod_of_dvd b (dvd_mul_right 3 q), Nat.mod_mod_of_dvd b (dvd_mul_left q 3)]
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, mem_image_of_mem _ hb⟩) (by
      intro x hx y hy he
      have eq := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
        ⟨(show x%3=y%3 from congrArg Prod.fst he), (show x%q=y%q from congrArg Prod.snd he)⟩
      obtain ⟨x',_,rfl⟩ := mem_image.mp hx
      obtain ⟨y',_,rfl⟩ := mem_image.mp hy
      simpa [Nat.ModEq] using eq)
  simpa [card_product, R] using h

end Erdos13NoThreeMultiples
end
section
namespace Erdos13NoThreeMultiples
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma third_count {v e : ℕ} {S : Finset ℕ} (sub : S ⊆ Ico v (v+e))
    {R : Finset ℕ} (mem : ∀ x ∈ S, x%3 ∈ R) :
    3*S.card ≤ e*R.card+2*R.card := by
  have decomp : e/3*3 + e%3 = e := by omega
  have h := Erdos13HalfOccupied.count_by_period 3 (e/3) (e%3) (by omega) R v S
    (by rwa [decomp]) mem
  have u := min_le_right (e%3) R.card
  by_cases small : e%3=0
  · rw [small,Nat.zero_min,Nat.add_zero] at h
    have t := congrArg (fun k : ℕ => k*R.card) decomp
    rw [small] at t
    nlinarith only [h,t,Nat.zero_le R.card]
  · have t := congrArg (fun k : ℕ => k*R.card) decomp
    have frac := Nat.mul_le_mul_right R.card (show 1 ≤ e%3 by omega)
    nlinarith only [h,t,frac,u]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma one_only {v q e : ℕ} {S : Finset ℕ} (hq : 0<q) (small : e≤q)
    (sub : S ⊆ Ico v (v+q+e)) (avoid : ∀ x ∈ S, ¬3∣x)
    (cop : (3:ℕ).Coprime q) :
    3*S.card ≤ 3*(S.image (·%q)).card+e+2 := by
  classical
  let D := S.filter fun x => v+q ≤ x ∧ x-q ∈ S
  let G := S.filter fun x => ¬(v+q ≤ x ∧ x-q ∈ S)
  have dsub : D ⊆ Ico (v+q) (v+q+e) := by
    intro x hx
    have h := mem_filter.mp hx
    exact mem_Ico.mpr ⟨h.2.1,(mem_Ico.mp (sub h.1)).2⟩
  have dres (x) (hx : x ∈ D) : x%3 ∈ ({(2*q)%3} : Finset ℕ) := by
    have h := mem_filter.mp hx
    have ha : x%3 ≠ 0 := fun hz => avoid x h.1 (Nat.dvd_of_mod_eq_zero hz)
    have hb : (x-q)%3 ≠ 0 := fun hz => avoid (x-q) h.2.2 (Nat.dvd_of_mod_eq_zero hz)
    have hc : q%3 ≠ 0 := fun hz =>
      (Nat.prime_three.coprime_iff_not_dvd.mp cop) (Nat.dvd_of_mod_eq_zero hz)
    apply mem_singleton.mpr
    have hqx : q ≤ x := by have := h.2.1; omega
    have eq₀ : (x-q)+q=x := Nat.sub_add_cancel hqx
    have eq₁ : x%3 = ((x-q)%3+q%3)%3 := by rw [← Nat.add_mod,eq₀]
    have eq₂ : (2*q)%3 = (2*(q%3))%3 := by rw [Nat.mul_mod]
    rw [eq₂]
    have hqr := Nat.mod_lt q (by decide : 0<3)
    have hxr := Nat.mod_lt (x-q) (by decide : 0<3)
    rcases (show q%3=1 ∨ q%3=2 by omega) with c|c <;>
      rcases (show (x-q)%3=1 ∨ (x-q)%3=2 by omega) with d|d <;>
      simp_all
  have countD := third_count dsub dres
  simp only [card_singleton,Nat.mul_one] at countD
  have uniq (x y : ℕ) (hx : x ∈ G) (hy : y ∈ G) (lt : x<y) (eq : x%q=y%q) : False := by
    have sx := mem_filter.mp hx
    have sy := mem_filter.mp hy
    have ix := mem_Ico.mp (sub sx.1)
    have iy := mem_Ico.mp (sub sy.1)
    have e : x ≡ y [MOD q] := eq
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' lt.le).mp e
    have tpos : 0<t := by
      by_contra hn
      have hzero := Nat.eq_zero_of_not_pos hn
      rw [hzero,Nat.mul_zero] at ht
      omega
    have ts : t<2 := by
      by_contra! hn
      have hh := Nat.mul_le_mul_left q hn
      omega
    have ht1 : t=1 := by omega
    rw [ht1,Nat.mul_one] at ht
    exact sy.2 ⟨by omega,(show y-q=x by omega) ▸ sx.1⟩
  have countG : G.card ≤ (S.image (·%q)).card := by
    apply card_le_card_of_injOn (fun x => x%q)
    · intro x hx
      exact mem_image_of_mem _ (mem_filter.mp hx).1
    · intro x hx y hy eq
      rcases lt_trichotomy x y with lt|he|lt
      · exact (uniq x y hx hy lt eq).elim
      · exact he
      · exact (uniq y x hy hx lt eq.symm).elim
  have part : D.card + G.card = S.card := S.card_filter_add_card_filter_not _
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma three_gap_tail {r N a q : ℕ} (hr : 3 ≤ r) (hq : 32*r < q) (qa : q ≤ a)
    (cop : (3:ℕ).Coprime q) (B : Finset ℕ) (avoid : ∀ b ∈ B, ¬3∣b)
    (han : a ≤ N) (sub : B ⊆ Ioc a N) (hR : r*(B.image (·%q)).card ≤ q+r-2) :
    (3*r+4)*B.card ≤ 3*N+6*r+6 := by
  classical
  let c := (B.image (·%q)).card
  let t := (N-a)/(3*q)
  let w := (N-a)%(3*q)
  let v := a+1+t*(3*q)
  let P := B.filter fun b => b < v
  let S := B.filter fun b => ¬b < v
  have dec : t*(3*q)+w = N-a := by simpa [t,w,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div (N-a) (3*q)
  have endpt := Nat.sub_add_cancel han
  have small : w < 3*q := Nat.mod_lt _ (by omega)
  have incP : P ⊆ Ico (a+1) (a+1+(t*(3*q)+0)) := by
    intro x hx
    have h := mem_filter.mp hx
    exact mem_Ico.mpr ⟨by have := (mem_Ioc.mp (sub h.1)).1; omega, by simpa [v] using h.2⟩
  have incS : S ⊆ Ico v (v+w) := by
    intro x hx
    have h := mem_filter.mp hx
    exact mem_Ico.mpr ⟨le_of_not_gt h.2,by dsimp [v]; have := (mem_Ioc.mp (sub h.1)).2; omega⟩
  have incB : S ⊆ B := filter_subset _ _
  have noS (x) (hx : x ∈ S) := avoid x (incB hx)
  let R := B.image (·%(3*q))
  have capR : R.card ≤ 2*c := paired_residues B cop avoid
  have capP : P.card ≤ t*(2*c) := by
    have h := Erdos13HalfOccupied.count_by_period (3*q) t 0 (by omega) R (a+1) P
      incP (fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1)
    simp only [Nat.zero_min,Nat.add_zero] at h
    exact h.trans (Nat.mul_le_mul_left _ capR)
  have capS : S.card ≤ 2*c := by
    have h := Erdos13HalfOccupied.count_by_period (3*q) 0 w small.le R v S
      (by simpa using incS) (fun x hx => mem_image_of_mem _ (incB hx))
    simp only [Nat.zero_mul,Nat.zero_add] at h
    exact (h.trans (min_le_right _ _)).trans capR
  have cardS : (S.image (·%q)).card ≤ c := card_le_card (image_subset_image incB)
  change r*c ≤ q+r-2 at hR
  have rc : r*c ≤ q+r := by omega
  have rc3 := Nat.mul_le_mul_right c hr
  have full : (3*r+4)*(2*c) ≤ 9*q := by nlinarith only [rc,rc3,hq]
  have cost : (3*r+4)*S.card ≤ 3*a+3*w+6*r+6 := by
    by_cases short : w≤q
    · have h := Erdos13HalfOccupied.count_by_period q 0 w short (S.image (·%q)) v S
        (by simpa using incS) (fun x hx => mem_image_of_mem _ hx)
      simp only [Nat.zero_mul,Nat.zero_add] at h
      have sc := ((h.trans (min_le_right _ _)).trans cardS)
      have rsc := (Nat.mul_le_mul_left r sc).trans rc
      have th := third_count (R := Icc 1 2) incS (fun x hx => by
        have h₁ : x%3 ≠ 0 := fun hz => noS x hx (Nat.dvd_of_mod_eq_zero hz)
        have h₂ := Nat.mod_lt x (by decide : 0<3)
        exact mem_Icc.mpr ⟨by omega,by omega⟩)
      simp at th
      nlinarith only [rsc,th,qa,Nat.zero_le r,Nat.zero_le w]
    by_cases high : 2*q ≤ w
    · have sc := (Nat.mul_le_mul_left (3*r+4) capS).trans full
      nlinarith only [sc,high,qa,Nat.zero_le r]
    let e := w-q
    have ed : e+q = w := Nat.sub_add_cancel (by omega)
    have short2 : e≤q := by omega
    have inc2 : S ⊆ Ico v (v+q+e) := by simpa only [show v+q+e=v+w by omega] using incS
    have central := one_only (by omega : 0<q) short2 inc2 noS cop
    have f := Nat.mul_le_mul_left (3*r-5) capS
    have h5 : 3*r-5+5=3*r := by omega
    have hs := congrArg (fun x : ℕ => x*S.card) h5
    have hc := congrArg (fun x : ℕ => x*(2*c)) h5
    nlinarith only [central,cardS,f,hs,hc,rc,qa,ed,Nat.zero_le c]
  have part : P.card + S.card = B.card := B.card_filter_add_card_filter_not _
  have fc := Nat.mul_le_mul_left t full
  have pc := Nat.mul_le_mul_left (3*r+4) capP
  rw [← part]
  nlinarith only [fc,pc,cost,dec,endpt]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem no_three_multiples_gap (r : ℕ) (hr : 3 ≤ r) (N : ℕ) (A : Finset ℕ)
    (sub : A ⊆ Icc 1 N) (avoid : ∀ b ∈ A, ¬3∣b) (free : FullColumns.Free r A) :
    A.card ≤ (3*N+6*r+6)/(3*r+4)+(32*r+1) := by
  let M := (3*N+6*r+6)/(3*r+4)
  have pos (a : ℕ) (ha : a ∈ A) := (mem_Icc.mp (sub ha)).1
  have select := OMA.Erdos13UpperShell.select_large_quotient (r:=r) (N := (r+1)*M) (K := 0)
    (L := 32*r) A pos (OMA.Erdos13Cyclic.witness_of_free (by omega) free pos) (by
      intro a ha q hq dvd quot
      let B := A.filter (a < ·)
      have hB : B ⊆ Ioc a N := by
        intro b hb
        have h := mem_filter.mp hb
        exact mem_Ioc.mpr ⟨h.2,(mem_Icc.mp (sub h.1)).2⟩
      have cop : (3:ℕ).Coprime q := Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun hz => avoid a ha (hz.trans dvd))
      have bound := three_gap_tail hr hq (Nat.le_of_dvd (pos a ha) dvd) cop B
        (fun b hb => avoid b (mem_filter.mp hb).1) (mem_Icc.mp (sub ha)).2 hB quot
      have divbound : B.card ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa only [Nat.mul_comm] using bound)
      simpa only [Nat.add_zero] using Nat.mul_le_mul_left (r+1) divbound)
  have bound : (r+1)*A.card ≤ (r+1)*(M+(32*r+1)) := by
    simpa only [Nat.add_zero,Nat.mul_add] using select
  exact Nat.le_of_mul_le_mul_left bound (by omega)

end Erdos13NoThreeMultiples
end
section
namespace OMA.Erdos13Mixed
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private lemma multiples_outside {r a : ℕ} {B : Finset ℕ} (div : 3∣a)
    (layer : ∀ b∈B,b/a∈Icc 1 r) (avoid : ∀ x∈complete B a r, ¬3∣x) :
    (B.filter (3∣·)).card+r*(complete B a r).card ≤ r*(B.image (·%a)).card := by
  classical
  let R := B.image (·%a)
  let P := complete B a r
  let T := B.filter (3∣·)
  have inc : P⊆R := filter_subset _ _
  have inj : T.card ≤ ((R\P) ×ˢ (Icc 1 r)).card := by
    apply card_le_card_of_injOn (fun x => (x%a,x/a))
    · intro x hx
      obtain ⟨xb,xd⟩ := mem_filter.mp hx
      apply mem_product.mpr
      refine ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ xb,?_⟩,layer x xb⟩
      intro full
      apply avoid _ full
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mod_mod_of_dvd x div,Nat.mod_eq_zero_of_dvd xd]
    · intro x _ y _ eq
      have e₁ := congrArg Prod.fst eq
      have e₂ := congrArg Prod.snd eq
      change x%a=y%a at e₁
      change x/a=y/a at e₂
      have h₁ := Nat.div_add_mod x a
      have h₂ := Nat.div_add_mod y a
      rw [e₁,e₂,h₂] at h₁
      exact h₁.symm
  have part : (R\P).card+P.card=R.card := card_sdiff_add_card_eq_card inc
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at inj
  have rhs := congrArg (fun x : ℕ => r*x) part
  change T.card+r*P.card ≤ r*R.card
  nlinarith only [rhs,inj]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private lemma three_global {a N : ℕ} {A B : Finset ℕ} (ha : 0<a)
    (sub : B⊆Ioc a N) (inc : B⊆A) (free : Free 3 A) (layer : ∀ b∈B,b/a∈Icc 1 3)
    (div : 3∣a) (avoid : ∀ x∈complete B a 3, ¬3∣x) {e : ℕ}
    (res : 3*(B.image (·%a)).card≤a+e) :
    52*B.card≤3*N+39*a+39*e+1285 := by
  let S := B.filter (fun b => ¬3∣b)
  have h := Erdos13NoThreeMultiples.no_three_multiples_gap 3 (by decide) N S
    (fun b hb => mem_Icc.mpr ⟨by have := (mem_Ioc.mp (sub (mem_filter.mp hb).1)).1; omega,
      (mem_Ioc.mp (sub (mem_filter.mp hb).1)).2⟩)
    (fun b hb => (mem_filter.mp hb).2)
    (fun b hb y hy => free b (inc (mem_filter.mp hb).1) y (fun i => inc (mem_filter.mp (hy i)).1))
  have bigger := Nat.mul_le_mul_left 13 h
  have floor := Nat.div_mul_le_self (3*N+24) 13
  have split := B.card_filter_add_card_filter_not (3∣·)
  have count := FullColumns.card_bound (B:=B) (a:=a) (J:=3) (by decide) layer
  have mult := multiples_outside div layer avoid
  change _ + S.card = _ at split
  simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub] at bigger count
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem critical_tail_gap (r F K : ℕ) (hr : 3≤r) (hF : 0<F) :
    ∃ M>0, ∃ C : ℕ, ∀ (m a : ℕ) (A B : Finset ℕ),
      let N := (r+1)*m
      let R := (B.image (·%a)).card
      let P := complete B a r
      0<a → r*a≤N → N≤(r+1)*a → B⊆Ioc a N → (∀ b∈B,b/a∈Icc 1 r) →
      B⊆A → Free r A → r*R≤a+K*(N.sqrt+1) →
      ((F*r+1)*P.card≤F*a ∨ (r=3 ∧ 3∣a ∧ ∀ u∈P,¬3∣u)) →
      M*(r+1)*B.card+m≤M*N+C*(N.sqrt+1) := by
  obtain ⟨k,full⟩ := complete_sqrt_bound r hr
  let H := F*r+1
  let j := r-1
  let U := j*K+k
  let V := 169*(H*r*U+H*j*K)
  let W := H*r*4*(39*U+39*K+1285)
  refine ⟨169*H*r,by dsimp [H]; positivity,V+W,?_⟩
  intro m a A B
  dsimp only
  intro ha small top sub layer inc free res cases
  let N := (r+1)*m
  let z := N.sqrt+1
  let R := (B.image (·%a)).card
  let P := complete B a r
  let b := B.card
  have ma : m≤a := Nat.le_of_mul_le_mul_left top (by omega)
  have jr : j+1=r := by dsimp [j]; omega
  have ct : b ≤ j*R + P.card := FullColumns.card_bound (by omega) layer
  have rp : r*R≤a+K*z := res
  have ps : P⊆Icc 1 (N-r*a) := by
    intro x hx
    have rows := (mem_filter.mp hx).2
    have lo := (mem_Ioc.mp (sub (rows 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)))).1
    have hi := (mem_Ioc.mp (sub (rows r (mem_Icc.mpr ⟨by omega,le_rfl⟩)))).2
    simp only [one_mul] at lo
    exact mem_Icc.mpr ⟨by omega,by change r*a+x≤N at hi; omega⟩
  have sz : (N-r*a).sqrt ≤ z := (Nat.sqrt_le_sqrt (Nat.sub_le _ _)).trans (by dsimp [z]; omega)
  have pp : r*P.card≤N-r*a+k*z :=
    (full _ _ _ _ inc free ps).trans (Nat.add_le_add_left (Nat.mul_le_mul_left k sz) _)
  have core : r*b+a ≤ r*a+j*K*z+r*P.card := by
    have l := Nat.mul_le_mul_left r ct
    have rr := Nat.mul_le_mul_left j rp
    have ss := congrArg (fun n : ℕ => n*a) jr
    nlinarith only [l,rr,ss]
  have basic : r*b+a ≤ N+U*z := by
    have exactD := Nat.sub_add_cancel (show r*a≤N from small)
    dsimp [U]
    nlinarith only [core,pp,exactD]
  have mulH : 0<H*r := by dsimp [H]; positivity
  have mn : m≤N := Nat.le_mul_of_pos_left _ (by omega)
  have zp : 1≤z := by dsimp [z]; omega
  change 169*H*r*(r+1)*b+m≤169*H*r*N+(V+W)*z
  rcases cases with gap|⟨eq,div,avoid⟩
  · have gap' : H*P.card≤F*a := gap
    have thin : H*r*b+a≤H*r*a+H*j*K*z := by
      have lhs := Nat.mul_le_mul_left H core
      have rhs := Nat.mul_le_mul_left r gap'
      have ed := congrArg (fun n : ℕ => n*a) (show H=F*r+1 from rfl)
      nlinarith only [lhs,rhs,ed]
    have mixed := Nat.mul_le_mul_left (H*r) basic
    have fin : H*r*(r+1)*b+a≤H*r*N+(H*r*U+H*j*K)*z := by
      nlinarith only [mixed,thin]
    have sc := Nat.mul_le_mul_left 169 fin
    dsimp [V]
    nlinarith only [sc,ma,Nat.zero_le a,Nat.zero_le (W*z)]
  · have f3 : Free 3 A := eq ▸ free
    have ly3 : ∀ b∈B,b/a∈Icc 1 3 := eq ▸ layer
    have av3 : ∀ x∈complete B a 3,¬3∣x := by simpa only [P,eq] using avoid
    have res3 : 3*R≤a+K*z := by simpa only [eq] using rp
    have bd : 52*b≤3*N+39*a+39*(K*z)+1285 :=
      three_global ha sub inc f3 ly3 div av3 res3
    have bas3 : 3*b+a≤N+U*z := by simpa only [eq] using basic
    have combined : 169*b≤42*N+39*U*z+39*K*z+1285 := by nlinarith only [bas3,bd]
    have pre : 169*(3+1)*b+m≤169*N+4*(39*U+39*K+1285)*z := by
      nlinarith only [combined,mn,zp]
    have sc := Nat.mul_le_mul_left (H*r) pre
    have high := Nat.le_mul_of_pos_left m mulH
    dsimp [W]
    rw [eq] at sc high ⊢
    nlinarith only [sc,high,Nat.zero_le (V*z)]

end OMA.Erdos13Mixed
end
section
namespace Erdos13ColumnModulo
open Finset FullColumns
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma scalar_card {q : ℕ} (k : ℕ) (kp : 0<k) [NeZero q] (R : Finset (ZMod q)) :
    R.card ≤ k*(R.image (fun x => k • x)).card := by
  let f (x : ZMod q) := (k • x,k*x.val/q)
  let T := R.image (fun x => k • x) ×ˢ range k
  have incl (x : ZMod q) (hx : x ∈ R) : f x ∈ T := by
    apply mem_product.mpr
    exact ⟨mem_image_of_mem _ hx,mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
      (Nat.mul_lt_mul_of_pos_left x.val_lt kp))⟩
  have inject (x : ZMod q) : (k • x).val = (k*x.val)%q := by
    have eq : (k • x : ZMod q) = ((k*x.val:ℕ):ZMod q) := by
      simp [nsmul_eq_mul]
    rw [eq,ZMod.val_natCast]
  have count := card_le_card_of_injOn f incl (by
    intro x hx y hy he
    have h₁ := congrArg (fun t : ZMod q × ℕ => t.1.val) he
    have h₂ := congrArg Prod.snd he
    change (k • x).val = (k • y).val at h₁
    change k*x.val/q = k*y.val/q at h₂
    rw [inject,inject] at h₁
    have xq := Nat.mod_add_div (k*x.val) q
    have yq := Nat.mod_add_div (k*y.val) q
    rw [h₁,h₂] at xq
    exact ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left kp (by omega)))
  simpa [T,Nat.mul_comm] using count

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma unrestricted_cycle {q r L : ℕ} [NeZero q] (hr : 3≤r)
    (R : Finset (ZMod q)) (hne : R.Nonempty) (aper : (r • R).addStab = {0})
    (excluded : ∀ x ∈ R, ∀ j ∈ Ioc r (r+L), j • x ∉ r • R) :
    r*R.card+L ≤ q+(r-1) ∧
    (∀ x ∈ R, L < addOrderOf x) ∧
    (∀ j ∈ Ioc r (r+L), j*(r*R.card)+R.card ≤ j*(q+(r-1)) ∧
        (j.Coprime q → (r+1)*R.card ≤ q+(r-1))) := by
  classical
  let S := r • R
  have growth : r*R.card ≤ S.card+(r-1) := by
    have h := Finset.card_nsmul_bound (r:=r) (by omega) R hne
    rwa [aper,card_singleton,Nat.mul_one] at h
  have pair (T : Finset (ZMod q)) (disj : Disjoint S T) : S.card+T.card ≤ q := by
    have count := (S∪T).card_le_univ
    rwa [card_union_of_disjoint disj,ZMod.card] at count
  have order_guard (x) (hx : x ∈ R) : L < addOrderOf x := by
    have pos := addOrderOf_pos x
    by_contra! h
    have bad := excluded x hx (r+addOrderOf x) (mem_Ioc.mpr ⟨by omega,by omega⟩)
    rw [add_nsmul,addOrderOf_nsmul_eq_zero,add_zero] at bad
    exact bad (nsmul_mem_nsmul hx)
  obtain ⟨x,hx⟩ := hne
  have orde := order_guard x hx
  let f (i : ℕ) := (r+1+i) • x
  have E := pair ((range L).image f) (disjoint_left.mpr (by
    intro y hy h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have := mem_range.mp hi
    exact excluded x hx _ (mem_Ioc.mpr ⟨by omega,by omega⟩) hy))
  have cardF : ((range L).image f).card=L := by
    rw [card_image_of_injOn,card_range]
    intro i hi j hj eq
    have same := (nsmul_eq_nsmul_iff_modEq.mp eq).add_left_cancel' (r+1)
    have iord := (mem_range.mp hi).trans orde
    have jord := (mem_range.mp hj).trans orde
    simpa [Nat.ModEq,Nat.mod_eq_of_lt iord,Nat.mod_eq_of_lt jord] using same
  rw [cardF] at E
  refine ⟨by omega,order_guard,?_⟩
  intro j hj
  have jp : 0<j := by have := (mem_Ioc.mp hj).1; omega
  let V := R.image (fun x => j • x)
  have packing := pair V (disjoint_left.mpr (by
    intro z hz h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact excluded x hx j hj hz))
  have sc := scalar_card j jp R
  change R.card ≤ j*V.card at sc
  have jpack := Nat.mul_le_mul_left j packing
  have jgrowth := Nat.mul_le_mul_left j growth
  refine ⟨by nlinarith only [sc,jgrowth,jpack],?_⟩
  intro cop
  have h : V.card=R.card := card_image_of_injective _ (coprime_scalar cop)
  rw [h] at packing
  rw [Nat.add_mul,Nat.one_mul]
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma small_three_unit {q : ℕ} (hp : 0<q) (sm : q ≤ 24) (dvd : 3 ∣ q) :
    (4:ℕ).Coprime q ∨ (5:ℕ).Coprime q := by
  obtain ⟨v,rfl⟩ := dvd
  have hi : v ≤ 8 := by omega
  have vp : 0<v := by omega
  interval_cases v <;> decide

def densityFactor (r : ℕ) := 2*(r+1)*r

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem universal_cycle {q r : ℕ} [NeZero q] (hr : 3≤r)
    (R : Finset (ZMod q)) (hne : R.Nonempty) (aper : (r • R).addStab = {0})
    (excluded : ∀ x ∈ R, ∀ j ∈ Ioc r ((r*r+1)/2), j • x ∉ r • R) :
    (densityFactor r*r+1)*R.card ≤ densityFactor r*q ∨
      (r=3 ∧ (q=3 ∨ q=6) ∧ ∀ x ∈ R, 2 < addOrderOf x) := by
  let L := (r*r+1)/2-r
  have quad := Nat.mul_le_mul_left r hr
  have rL : r+L=(r*r+1)/2 := by dsimp [L]; omega
  have ll : 2 ≤ L := by dsimp [L]; omega
  obtain ⟨span,guard,per⟩ := unrestricted_cycle (L:=L) hr R hne aper (by rwa [rL])
  have one := (per (r+1) (mem_Ioc.mpr ⟨by omega,by omega⟩)).1
  let s := R.card
  change r*s+L ≤ q+(r-1) at span
  change (r+1)*(r*s)+s ≤ (r+1)*(q+(r-1)) at one
  by_cases strict : r*s<q
  · left
    change (densityFactor r*r+1)*s ≤ densityFactor r*q
    by_cases big : 2*(r+1)*(r-1) ≤ s
    · have cut : (2*(r+1)*r+1)*s ≤ 2*(r+1)*q := by nlinarith only [one,big]
      have diff := Nat.mul_le_mul_left (densityFactor r-2*(r+1)) strict.le
      have band : 2*(r+1) ≤ densityFactor r := by
        exact (by simpa only [Nat.mul_one,densityFactor] using Nat.mul_le_mul_left (2*(r+1)) (show 1≤r by omega))
      have dec := Nat.sub_add_cancel band
      have eqL := congrArg (fun z : ℕ => z*(r*s)) dec
      have eqR := congrArg (fun z : ℕ => z*q) dec
      nlinarith only [cut,diff,eqL,eqR]
    · have small : s ≤ densityFactor r :=
        (le_of_lt (lt_of_not_ge big)).trans (Nat.mul_le_mul_left _ (Nat.sub_le r 1))
      have diff := Nat.mul_le_mul_left (densityFactor r) (show r*s+1≤q by omega)
      nlinarith only [diff,small]
  · right
    have eqr : r=3 := by
      by_contra! no
      have g : 4≤r := by omega
      have sq := Nat.mul_le_mul_left r g
      have cut : r≤L := by dsimp [L]; omega
      omega
    subst r
    have lval : L=2 := by decide
    have eq : 3*s=q := by omega
    have sm : q≤24 := by omega
    have cop := small_three_unit (NeZero.pos q) sm (show 3∣q from ⟨s,eq.symm⟩)
    have sharp : 4*s ≤ q+2 := by
      rcases cop with h|h
      · exact (per 4 (mem_Ioc.mpr ⟨by decide,by omega⟩)).2 h
      · exact (per 5 (mem_Ioc.mpr ⟨by decide,by omega⟩)).2 h
    have hp := NeZero.pos q
    exact ⟨rfl,by omega,by simpa [lval] using guard⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem complete_universal {r a : ℕ} (hr : 3≤r) (ha : 0<a) (P : Finset ℕ)
    {A : Finset ℕ} (off : ∀ u ∈ P, 0 < u ∧ u<a)
    (lifts : ∀ u ∈ P, ∀ i ∈ Icc 1 r, i*a+u ∈ A) (free : Free r A) :
    (densityFactor r*r+1)*P.card ≤ densityFactor r*a ∨
      r=3 ∧ 3∣a ∧ ∀ u ∈ P, ¬3∣u := by
  classical
  by_cases hn : P.Nonempty
  · let L := (r*r+1)/2-r
    have quad := Nat.mul_le_mul_left r hr
    have rL : r+L=(r*r+1)/2 := by dsimp [L]; omega
    obtain ⟨q,hq,dvd,aper,excluded⟩ := reduce_columns (r:=r) (L:=L) ha P hn (by
      intro u hu j hj f hf
      have h := mem_Ioc.mp hj
      have e : r+(j-r)=j := by omega
      simpa only [e] using dilate_range hr (j:=j-r) (by omega) (by omega) off lifts free u hu f hf)
    let : NeZero q := ⟨hq.ne'⟩
    let R := P.image (fun x : ℕ => (x : ZMod q))
    rcases universal_cycle hr R (hn.image _) aper (by rwa [←rL]) with bound|⟨r3,q36,ord⟩
    · left
      let T := P.image (·%q)
      have eq : R.image ZMod.val=T := by
        dsimp [R,T]
        rw [image_image]
        exact image_congr (fun x _ => ZMod.val_natCast _ _)
      have dense : T.card=R.card := eq ▸ card_image_of_injective _ (ZMod.val_injective q)
      have dec : a/q*q=a := Nat.div_mul_cancel dvd
      have cap := Erdos13HalfOccupied.count_by_period q (a/q) 0 (Nat.zero_le _) T 0 P (by
        intro x hx
        have := (off x hx).2
        simpa only [Nat.zero_add,Nat.add_zero,dec,mem_Ico,Nat.zero_le,true_and] using this)
        (fun x hx => mem_image_of_mem _ hx)
      simp only [min_eq_left (Nat.zero_le _),Nat.add_zero,dense] at cap
      have a1 := Nat.mul_le_mul_left (densityFactor r*r+1) cap
      have a2 := Nat.mul_le_mul_left (a/q) bound
      have aid := congrArg (fun z : ℕ => densityFactor r*z) dec
      nlinarith only [a1,a2,aid]
    · have dq : 3 ∣ q := by rcases q36 with rfl|rfl <;> decide
      refine Or.inr ⟨r3,dq.trans dvd,?_⟩
      intro u hu dvu
      have quo : q ∣ 2*u := by
        obtain ⟨j,rfl⟩ := dvu
        rcases q36 with e|e <;> rw [e]
        · exact ⟨2*j,by ring⟩
        · exact ⟨j,by ring⟩
      have zero : 2 • (u : ZMod q)=0 := by
        rw [nsmul_eq_mul]
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff _ _).mpr quo
      have div := addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero
      have cap := Nat.le_of_dvd (by decide : 0<2) div
      exact (Nat.not_lt_of_ge cap) (ord _ (mem_image_of_mem _ hu))
  · left
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp

end Erdos13ColumnModulo
end
section
namespace OMA.Erdos13Universal
open Finset FullColumns OMA.Erdos13ManyLayers Erdos13ColumnModulo
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem boundary_sparse_stability (r : ℕ) (hr : 3≤r) : ∃ W C : ℕ, 0<W ∧
    ∀ (m : ℕ) (A : Finset ℕ), (∀ a∈A, 0<a ∧ m≤a ∧ a≤(r+1)*m) → Free r A →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m → W*A.card+m ≤ W*m+C := by
  classical
  let F := densityFactor r
  have fpos : 0<F := by dsimp [F,densityFactor]; positivity
  obtain ⟨M,mp,Cₗ,low⟩ := OMA.Erdos13Mixed.critical_tail_gap r F r hr fpos
  obtain ⟨Cₕ,high⟩ := sparse_top_stability r hr
  let Wₕ := 24*r*r*(r+1)+1
  let Wₗ := M*(r+1)
  let W := Wₗ+Wₕ+1
  let E := (W+1)*(Cₗ+Cₕ)
  let Q := E+W
  have wpos : 0<W := by dsimp [W]; omega
  refine ⟨2*W,2*Q*(2*Q*(r+1)+1),by positivity,?_⟩
  intro m A sub free sp
  let N := (r+1)*m
  have pos (a : ℕ) (ha : a∈A) := (sub a ha).1
  have mm : m ≤ W*m := by simpa using Nat.mul_le_mul_right m wpos
  have selected := OMA.Erdos13UpperShell.select_large_scaled (r:=r) (L:=N.sqrt) (t:=W)
    (N:=W*m-m) (K:=E*(N.sqrt+1)) A pos (OMA.Erdos13Cyclic.witness_of_free (by omega) free pos) (by
    intro a ha d hd dvd quot
    let B := A.filter (a<·)
    have inc : B ⊆ A := filter_subset _ _
    have hB : B ⊆ Ioc a N := fun x hx => mem_Ioc.mpr ⟨(mem_filter.mp hx).2,(sub x (inc hx)).2.2⟩
    have freeB : Free r B := fun a ha b hb => free _ (inc ha) b (fun i => inc (hb i))
    have ap := pos a ha
    have top : N≤(r+1)*a := Nat.mul_le_mul_left _ (sub a ha).2.1
    have lim : W*B.card+m ≤ W*m+E*(N.sqrt+1) := by
      by_cases earlier : N ≤ r*a
      · have span (x) (hx : x∈B) : 0<x ∧ N≤r*x ∧ x≤N := ⟨pos _ (inc hx),
          earlier.trans (Nat.mul_le_mul_left _ (mem_Ioc.mp (hB hx)).1.le),(mem_Ioc.mp (hB hx)).2⟩
        have h := high m B span freeB
          ((Nat.mul_le_mul_left 2 (card_le_card (inter_subset_inter (Subset.rfl) inc))).trans sp)
        have sharp : Wₕ*B.card+m ≤ Wₕ*m+Cₕ := by dsimp [Wₕ]; nlinarith only [h]
        have lifted := lift_weight (W:=W) (by dsimp [Wₕ]; omega) (by dsimp [W]; omega) sharp
        have c : Cₕ ≤ (Cₗ+Cₕ)*(N.sqrt+1) := by nlinarith [Nat.zero_le (Cₕ*N.sqrt),Nat.zero_le (Cₗ*N.sqrt)]
        have extra := Nat.mul_le_mul_left (W+1) c
        dsimp [E]
        nlinarith only [lifted,extra]
      · have dpos : 0<d := by omega
        have ball := OMA.Erdos13Cyclic.residue_bound_of_quotient B ap dpos dvd quot
        have ab : a/d ≤ N.sqrt := by
          apply Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dpos).mpr ?_)
          exact lt_of_le_of_lt (sub a ha).2.2 (lt_of_lt_of_le (Nat.lt_succ_sqrt N) (Nat.mul_le_mul_left _ hd))
        have resid : r*(B.image (·%a)).card ≤ a+r*(N.sqrt+1) := by
          have b := Nat.mul_le_mul_right r ab
          nlinarith only [ball,b,Nat.zero_le r]
        have layers (x) (hx : x∈B) : x/a∈Icc 1 r := by
          have z := mem_Ioc.mp (hB hx)
          refine mem_Icc.mpr ⟨Nat.div_pos z.1.le ap, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ap).mpr ?_)⟩
          by_contra! ge
          change (r+1)*a ≤ x at ge
          have eq : x=(r+1)*a := by omega
          have dxa : a ∣ x := eq ▸ dvd_mul_left _ _
          apply free a ha (fun _ => x) (fun _ => inc hx) (fun _ => z.1)
          simpa using dxa.trans (dvd_mul_left x r)
        let P := complete B a r
        have lifts (u) (hu : u∈P) (i) (hi : i∈Icc 1 r) : i*a+u∈B := (mem_filter.mp hu).2 i hi
        have off (u) (hu : u∈P) : 0<u ∧ u<a := by
          obtain ⟨x,hx,eq⟩ := mem_image.mp (mem_filter.mp hu).1
          have fst := (mem_Ioc.mp (hB (lifts u hu 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)))).1
          rw [one_mul] at fst
          exact ⟨by omega, eq ▸ Nat.mod_lt x ap⟩
        have dich := complete_universal hr ap P off (fun u hu i hi => inc (lifts u hu i hi)) free
        have h := low m a A B ap (by omega) top hB layers inc free resid dich
        have hh : Wₗ*B.card+m≤Wₗ*m+Cₗ*(N.sqrt+1) := by simpa only [Wₗ,N,Nat.mul_assoc] using h
        have wp : 0<Wₗ := by dsimp [Wₗ]; positivity
        have lifted := lift_weight (W:=W) wp (by dsimp [W]; omega) hh
        have cc := Nat.mul_le_mul_right (N.sqrt+1) (show Cₗ≤Cₗ+Cₕ by omega)
        have extra := Nat.mul_le_mul_left (W+1) cc
        dsimp [E]
        nlinarith only [lifted,extra]
    change W*B.card ≤ W*m-m+E*(N.sqrt+1)
    omega)
  have approx : W*A.card+m ≤ W*m+Q*(N.sqrt+1) := by
    calc
      W*A.card+m ≤ (W*m-m+E*(N.sqrt+1)+W*(N.sqrt+1))+m := Nat.add_le_add_right selected m
      _ = W*m+Q*(N.sqrt+1) := by
        dsimp only [Q]
        rw [Nat.add_mul E W (N.sqrt+1)]
        omega
  have small := sqrt_absorb r m Q
  change 2*Q*(N.sqrt+1) ≤ _ at small
  nlinarith only [approx,small]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem global_subreciprocal (r : ℕ) (hr : 3≤r) : ∃ M C : ℕ, 0<M ∧ ∀ (N : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 N → Free r A → (M*r+1)*A.card ≤ M*N+C := by
  obtain ⟨W,C,wp,h⟩ := boundary_sparse_stability r hr
  obtain ⟨K,cap⟩ := global_of_sparse hr wp h
  exact ⟨2*W*(r+1),K,by positivity,cap⟩

end OMA.Erdos13Universal
end
section
namespace Erdos13ProgressionCount
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem normalize {r g N : ℕ} (gp : 0<g) (A : Finset ℕ) (sub : A⊆Icc 1 N)
    (div : ∀ x∈A,g∣x) (free : Free r A) :
    ∃ B : Finset ℕ, B⊆Icc 1 (N/g) ∧ Free r B ∧ A.card ≤ B.card ∧ ∀ x∈B,g*x∈A := by
  let B := (Icc 1 (N/g)).filter (fun x => g*x∈A)
  have mem (x) (hx : x∈B) := (mem_filter.mp hx).2
  refine ⟨B,filter_subset _ _,?_,?_,mem⟩
  · intro a ha b hb hlt dv
    apply free (g*a) (mem a ha) (fun i => g*b i) (fun i => mem _ (hb i))
      (fun i => Nat.mul_lt_mul_of_pos_left (hlt i) gp)
    obtain ⟨k,eq⟩ := dv
    exact ⟨k,by rw [←mul_sum,eq,Nat.mul_assoc]⟩
  · apply card_le_card_of_injOn (fun x => x/g)
    · intro x hx
      change x∈A at hx
      have eq := Nat.mul_div_cancel' (div x hx)
      have bounds := mem_Icc.mp (sub hx)
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨?_,Nat.div_le_div_right bounds.2⟩,by change g*(x/g)∈A; rwa [eq]⟩
      apply Nat.pos_of_ne_zero
      intro zero
      change x/g=0 at zero
      rw [zero,Nat.mul_zero] at eq
      omega
    · intro x hx y hy he
      exact (Nat.mul_div_cancel' (div x hx)).symm.trans
        ((congrArg (g*·) he).trans (Nat.mul_div_cancel' (div y hy)))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem any_class_bound (r : ℕ) (hr : 3≤r) :
    ∃ C : ℕ, ∀ (N q c : ℕ), 2≤q → ∀ A : Finset ℕ, A⊆Icc 1 N →
      (∀ x∈A,x ≡ c [MOD q]) → Free r A → A.card ≤ N/(r+q)+C := by
  obtain ⟨M,C,mp,global⟩ := OMA.Erdos13Universal.global_subreciprocal r hr
  refine ⟨C+r+3,?_⟩
  intro N q c hq A sub cg free
  let g := c.gcd q
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (by omega)
  have gc : g∣c := Nat.gcd_dvd_left _ _
  have gq : g∣q := Nat.gcd_dvd_right _ _
  have div (x) (hx : x∈A) : g∣x := ((cg x hx).dvd_iff gq).mpr gc
  obtain ⟨B,subB,freeB,card,mem⟩ := normalize gp A sub div free
  have eq := Nat.mul_div_cancel' gq
  have dp : 0<q/g := Nat.div_pos (Nat.le_of_dvd (by omega) gq) gp
  by_cases big : 2≤q/g
  · have cop : (c/g).Coprime (q/g) := Nat.coprime_div_gcd_div_gcd gp
    have bc (x) (hx : x∈B) : x ≡ c/g [MOD q/g] := by
      apply Nat.ModEq.mul_left_cancel' gp.ne'
      rw [Nat.mul_div_cancel' gc,eq]
      exact cg _ (mem _ hx)
    have cap := Erdos13ReducedProgression.reduced_progression_bound hr big cop B subB bc freeB
    have den : r+q ≤ g*(r+q/g) := by
      rw [Nat.mul_add,eq]
      have := Nat.le_mul_of_pos_left r gp
      omega
    rw [Nat.div_div_eq_div_mul] at cap
    have := Nat.div_le_div_left den (by omega : 0<r+q) (a:=N)
    omega
  · have one : q/g=1 := by omega
    rw [one,Nat.mul_one] at eq
    have hgg : 2≤g := by omega
    have h := global (N/g) B subB freeB
    have bound : r*B.card ≤ N/g+C := by
      apply Nat.le_of_mul_le_mul_left _ mp
      have cmax := Nat.le_mul_of_pos_left C mp
      rw [Nat.mul_add]
      rw [Nat.add_mul, Nat.one_mul] at h
      nlinarith only [h,cmax,Nat.zero_le B.card]
    have upper : B.card ≤ (N/g)/r+C := by
      by_contra! fail
      have t := Nat.mul_le_mul_left r (show (N/g)/r+C+1≤B.card by omega)
      have divrel := Nat.mod_add_div (N/g) r
      have rem := Nat.mod_lt (N/g) (show 0<r by omega)
      have cm := Nat.le_mul_of_pos_left C (show 0<r by omega)
      nlinarith only [bound,t,divrel,rem,cm]
    have den : r+g ≤ g*r := by
      nlinarith [Nat.zero_le ((r-2)*(g-2)),Nat.sub_add_cancel (show 2≤r by omega),
        Nat.sub_add_cancel (show 2≤g by omega)]
    rw [Nat.div_div_eq_div_mul] at upper
    have := Nat.div_le_div_left den (by omega : 0<r+g) (a:=N)
    rw [←eq]
    omega

end Erdos13ProgressionCount
end
section
namespace Erdos13SmallPeriod
open Finset FullColumns Erdos13SignedCores Erdos13PivotParity
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem scaled_three : ∃ D : ℕ, ∀ {N d : ℕ}, 0<d → ∀ A : Finset ℕ, A⊆Icc 1 N →
    (∀ x∈A,d∣x) → Free 3 A → 3*A.card≤N/d+D := by
  obtain ⟨M,C,mp,global⟩ := OMA.Erdos13Universal.global_subreciprocal 3 (by decide)
  refine ⟨C,?_⟩
  intro N d dp A sub div free
  obtain ⟨B,sb,fb,le,_⟩ := Erdos13ProgressionCount.normalize dp A sub div free
  have h := global (N/d) B sb fb
  have h' : 3*B.card≤N/d+C := by
    apply Nat.le_of_mul_le_mul_left _ mp
    have cost := Nat.le_mul_of_pos_left C mp
    nlinarith only [h,cost,Nat.zero_le B.card]
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem exact_gap : ∃ K : ℕ, ∀ (p n : ℕ) [NeZero (6*p)] (A : Finset ℕ) (R : Finset (ZMod (6*p))),
    let N := 12*(n*(6*p))*9^4
    A⊆Icc 1 N → (∀ j,0<j → j≤3 → Free j A) → (∀ x∈A,(x : ZMod (6*p))∈R) →
    (∀ x∈R,-x∉R) → (∀ x∈R,∀ y∈R,-(x+y)∉R) → 401*A.card≤100*N+K := by
  classical
  obtain ⟨C,progression⟩ := Erdos13ProgressionCount.any_class_bound 3 (by decide)
  obtain ⟨D,sc⟩ := scaled_three
  refine ⟨401*(C+D+1),?_⟩
  intro p n inst A R N sub strong supp pair triple
  let t := 12*n*9^4
  have nt : N=t*(6*p) := by dsimp [N,t]; ring
  have f := strong 3 (by decide) (by decide)
  let O := oddPart R
  let E := evenPart R
  let A₁ := A.filter Odd
  let A₀ := A.filter (fun x=>¬Odd x)
  have part : A₁.card+A₀.card=A.card := A.card_filter_add_card_filter_not Odd
  have ao : A₁⊆A := filter_subset _ _
  have ae : A₀⊆A := filter_subset _ _
  have freeIn {B : Finset ℕ} (inc : B⊆A) : Free 3 B := fun a ha b hb => f a (inc ha) b (fun i=>inc (hb i))
  have oo (x) (hx : x∈A₁) : (x : ZMod (6*p))∈O := mem_filter.mpr
    ⟨supp x (ao hx),(parity_nat p x).mpr (mem_filter.mp hx).2⟩
  have ee (x) (hx : x∈A₀) : (x : ZMod (6*p))∈E := by
    apply mem_filter.mpr
    refine ⟨supp x (ae hx),?_⟩
    have choices : ∀ v : ZMod 2,v=0 ∨ v=1 := by decide
    exact (choices _).resolve_right (fun h=>(mem_filter.mp hx).2 ((parity_nat p x).mp h))
  have high := progression N 2 1 (by decide) A₁ (ao.trans sub) (fun x hx=>by
    change x%2=1%2
    exact Nat.odd_iff.mp (mem_filter.mp hx).2) (freeIn ao)
  have oddCap : 5*A₁.card≤N+5*C := by omega
  by_cases heavy : 6*p<4*O.card+E.card
  · obtain ⟨d,dl,div,case⟩ := rigid R pair triple heavy
    have ev := sc (by omega : 0<d) A₀ (ae.trans sub) (fun x hx=>div _ (ee _ hx)) (freeIn ae)
    rcases case with wide|⟨c,cls⟩
    · have de := Nat.div_le_div_left wide (by decide : 0<8) (a:=N)
      omega
    · have de := Nat.div_le_div_left dl (by decide : 0<4) (a:=N)
      have o := progression N d c (by omega) A₁ (ao.trans sub) (fun x hx=>cls _ (oo _ hx)) (freeIn ao)
      have dd := Nat.div_le_div_left (show 7≤3+d by omega) (by decide : 0<7) (a:=N)
      omega
  · let oddNums := (range (N/2)).image (fun i=>2*i+1)
    let hit (x : ℕ) := (x : ZMod (6*p))∈R ∨ -(x : ZMod (6*p))∈R
    let Y := oddNums.filter hit
    let W := oddNums.filter (fun x=>¬hit x)
    have data (x) (hx : x∈oddNums) : x∈Icc 1 N ∧ Odd x := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have lt := mem_range.mp hi
      exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,⟨i,rfl⟩⟩
    have cnt : oddNums.card=N/2 := by
      rw [show oddNums.card=(range (N/2)).card from card_image_of_injective _ (by intro x y h; dsimp at h; omega),card_range]
    have yc := periodic_cap (O∪-O) 0 t Y (by
      intro x hx
      obtain ⟨l,h⟩ := mem_Icc.mp (data _ (mem_filter.mp hx).1).1
      exact mem_Ioc.mpr ⟨l,by omega⟩) (by
        intro x hx
        obtain ⟨u,g⟩ := mem_filter.mp hx
        have px := (parity_nat p _).mpr (data _ u).2
        rcases g with pos|neg
        · exact mem_union_left _ (mem_filter.mpr ⟨pos,px⟩)
        · apply mem_union_right
          apply mem_neg.mpr
          exact ⟨-(x : ZMod (6*p)),mem_filter.mpr ⟨neg,by rw [map_neg,px]; decide⟩,neg_neg _⟩)
    have uc := card_union_le O (-O)
    rw [card_neg] at uc
    have ec := periodic_cap E 0 t A₀ (by intro x hx; obtain ⟨l,h⟩ := mem_Icc.mp (sub (ae hx)); exact mem_Ioc.mpr ⟨l,by omega⟩) ee
    have ys : Y.card+W.card=oddNums.card := oddNums.card_filter_add_card_filter_not hit
    have twice : 2*(N/2)=N := by
      have e : N=2*(3*t*p) := by rw [nt]; ring
      omega
    have cost : A₀.card≤2*W.card := by
      have light := Nat.mul_le_mul_left t (by omega : 4*O.card+E.card≤6*p)
      nlinarith only [light,ec,Nat.mul_le_mul_left t uc,yc,twice,nt,ys,cnt]
    obtain ⟨Q,clean,sym,lim⟩ := clean_support p
    have strip := weighted_periods Q R clean sym pair triple lim n 4 1 A W sub strong
      (fun x hx=>by simpa using supp x hx) (fun x hx=>(data _ (mem_filter.mp hx).1).1)
      (fun x hx=>(data _ (mem_filter.mp hx).1).2) (by
        intro x hx
        have no := (mem_filter.mp hx).2
        simpa only [one_smul] using (show (x : ZMod (6*p))∉R ∧ -(x : ZMod (6*p))∉R from
          ⟨fun h=>no (Or.inl h),fun h=>no (Or.inr h)⟩))
    change 8*A.card+W.card≤2*N+9*(12*(n*(6*p))) at strip
    have acc : 729*(9*(12*(n*(6*p))))=N := by dsimp [N]; ring
    omega

end Erdos13SmallPeriod
end
section
namespace Erdos13SmallPeriod
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem strong_pivot : ∃ C : ℕ, ∀ {N a : ℕ} (A : Finset ℕ), A⊆Icc 1 N → a∈A →
    (∀ j,0<j → j≤3 → Free j A) → 401*A.card≤100*N+47239601*a+C := by
  classical
  obtain ⟨C,gap⟩ := exact_gap
  refine ⟨C,?_⟩
  intro N a A sub ha strong
  have ap := (mem_Icc.mp (sub ha)).1
  let : NeZero (6*a) := ⟨by omega⟩
  let B := A.filter (a<·)
  let R := B.image (fun x : ℕ=>(x : ZMod (6*a)))
  let n := N/(472392*a)+1
  have vpos : 0<472392*a := by omega
  have hi := (Nat.lt_mul_div_succ N vpos).le
  have up := Nat.div_mul_le_self N (472392*a)
  have ends : N≤12*(n*(6*a))*9^4 ∧ 12*(n*(6*a))*9^4≤N+472392*a := by
    change N≤472392*a*n at hi
    have e : 12*(n*(6*a))*9^4=(472392*a)*n := by ring
    rw [e]
    refine ⟨hi,?_⟩
    dsimp [n]
    nlinarith only [up]
  have inc : B⊆A := filter_subset _ _
  have fit : B⊆Icc 1 (12*(n*(6*a))*9^4) := inc.trans (sub.trans (Icc_subset_Icc_right ends.1))
  have lift {x} (hx : x∈R) : ∃ b∈A,a<b ∧ (b : ZMod (6*a))=x := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨u,l⟩ := mem_filter.mp hb
    exact ⟨b,u,l,rfl⟩
  have no (j : ℕ) (jp : 0<j) (jr : j≤3) (v : Fin j→ZMod (6*a)) (ok : ∀ i,v i∈R) :
      (∑ i,v i)≠0 := by
    choose b mem lt eq using fun i=>lift (ok i)
    intro z
    apply strong j jp jr a ha b mem lt
    apply (dvd_mul_left a 6).trans
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_sum,eq] using z
  have pair (x) (hx : x∈R) : -x∉R := by
    intro nx
    apply no 2 (by decide) (by decide) ![x,-x] (by intro i; fin_cases i <;> assumption)
    simp [Fin.sum_univ_two]
  have triple (x) (hx : x∈R) (y) (hy : y∈R) : -(x+y)∉R := by
    intro nz
    apply no 3 (by decide) (by decide) ![x,y,-(x+y)] (by intro i; fin_cases i <;> assumption)
    simp [Fin.sum_univ_three,←add_assoc]
  have cap := gap a n B R fit
    (fun j jp jr x hx b hb=>strong j jp jr x (inc hx) b (fun i=>inc (hb i)))
    (fun x hx=>mem_image_of_mem _ hx) pair triple
  have low : A.filter (fun x=>¬a<x)⊆Icc 1 a := by
    intro x hx
    obtain ⟨m,sm⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (sub m)).1,by omega⟩
  have cnt := card_le_card low
  simp only [Nat.card_Icc,Nat.add_one_sub_one] at cnt
  have part : B.card+(A.filter (fun x=>¬a<x)).card=A.card := A.card_filter_add_card_filter_not _
  omega

end Erdos13SmallPeriod
end
section
namespace Erdos13FourRow
open Finset FullColumns
open scoped Pointwise
def height (i : Fin 4) : ℕ := i.val+1

def usable (i j m : Fin 4) (s : Bool) : Prop :=
  j ≠ m ∧ (i<j ∨ (i=j ∧ s=true))

private instance (i j m : Fin 4) (s : Bool) : Decidable (usable i j m s) := by
  unfold usable
  infer_instance

def cert (n : ℕ) : Prop :=
  ∀ (m : Fin n → Fin 4) (s : Fin n → Bool) (c : Fin 3),
    c.val < (univ.filter fun i => s i = true).card →
    ∃ d : Fin 4, ∃ b : Fin n → Fin 4, (∀ i, usable d (b i) (m i) (s i)) ∧
      (∑ i, height (b i))+c.val=5*height d

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem cert_two : cert 2 := by unfold cert; decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem cert_three : cert 3 := by unfold cert; decide

end Erdos13FourRow
end
section
namespace Erdos13FourRow
open Finset
def coeff (z i : ℕ) : Fin 4 := ⟨(z/(12*4^i))%4,Nat.mod_lt _ (by decide)⟩

end Erdos13FourRow
end
section
namespace Erdos13FourRow
open Finset FullColumns
open scoped Pointwise
def full (A : Finset ℕ) (a x : ℕ) := ∀ i : Fin 4, height i*a+x∈A

def almost (A : Finset ℕ) (a x : ℕ) := ∃ m : Fin 4, ∀ i : Fin 4, i≠m → height i*a+x∈A

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private lemma lift_sum {n a x : ℕ} {A : Finset ℕ} (hn : n≤3) (hc : cert n)
    (xp : 0<x) (xs : 5*x<a) (fx : full A a x) (free : Free n A)
    (y : Fin n → ℕ) (ya : ∀ i,y i<a) (hy : ∀ i,almost A a (y i)) :
    ¬(∑ i,y i) ≡ 5*x [MOD a] := by
  classical
  intro rel
  let s (i : Fin n) := decide (x<y i)
  let p := (univ.filter fun i=>s i=true).card
  have upper : (∑ i,y i) < 5*x+p*a := by
    have pt (i : Fin n) : y i ≤ (if s i=true then a else 0)+x := by
      have yi := ya i
      by_cases e : x<y i <;> simp [s,e] <;> omega
    have lim := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => pt i
    simp only [sum_add_distrib,sum_ite,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at lim
    change (∑ i,y i) ≤ p*a+n*x at lim
    have := Nat.mul_le_mul_right x hn
    omega
  have ext := Nat.div_add_mod (∑ i,y i) a
  have eqmod : (∑ i,y i)%a=5*x := Eq.trans rel (Nat.mod_eq_of_lt xs)
  rw [eqmod] at ext
  let k := (∑ i,y i)/a
  have eq : k*a+5*x=∑ i,y i := by simpa only [k,Nat.mul_comm a] using ext
  have kp : k<p := Nat.lt_of_mul_lt_mul_right (show k*a<p*a by omega)
  have pn : p≤n := by simpa [p] using card_filter_le (s := (univ : Finset (Fin n))) (fun i => s i=true)
  choose m hm using hy
  obtain ⟨d,b,valid,total⟩ := hc m s ⟨k,by omega⟩ kp
  apply free _ (fx d) (fun i => height (b i)*a+y i) (fun i=>hm i _ (valid i).1)
  · intro i
    rcases (valid i).2 with lt|⟨e,up⟩
    · have ord : height d+1≤height (b i) := by change d.val+1+1≤(b i).val+1; exact Nat.succ_le_succ lt
      have step := Nat.mul_le_mul_right a ord
      rw [Nat.add_mul,Nat.one_mul] at step
      omega
    · have xy := of_decide_eq_true up
      rw [e]
      omega
  · refine ⟨5,?_⟩
    change (∑ i,height (b i))+k=5*height d at total
    have step := congrArg (· * a) total
    rw [Nat.add_mul,Nat.mul_assoc] at step
    rw [sum_add_distrib,←sum_mul]
    omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem avoid_sum {n a x : ℕ} {A : Finset ℕ}
    (hn : 0<n) (hn' : n≤3) (xp : 0<x) (xs : 5*x<a) (fx : full A a x)
    (free : ∀ j,0<j → j≤3 → Free j A) (y : Fin n → ℕ)
    (ya : ∀ i,y i<a) (hy : ∀ i,almost A a (y i)) : ¬(∑ i,y i) ≡ 5*x [MOD a] := by
  interval_cases n
  · intro rel
    have h : y 0=5*x := by
      simpa [Fin.sum_univ_one,Nat.ModEq,Nat.mod_eq_of_lt (ya 0),Nat.mod_eq_of_lt xs] using rel
    obtain ⟨m,hm⟩ := hy 0
    let j : Fin 4 := if m=1 then 2 else 1
    have ji : j ≠ m := by by_cases v : m=1
                          · simp [j,v]
                          · simpa [j,v] using Ne.symm v
    let k : Fin 4 := if m=1 then 2 else 3
    have len : height j+height k=6 := by by_cases v : m=1 <;> simp [j,k,v,height]
    have jo : 2≤height j := by by_cases v : m=1 <;> simp [j,v,height]
    have ko : 2≤height k := by by_cases v : m=1 <;> simp [k,v,height]
    have v := free 2 (by decide) (by decide) _ (fx 0)
      ![height j*a+y 0,height k*a+x]
      (by intro i; fin_cases i; exact hm j ji; exact fx k)
    have ja := Nat.mul_le_mul_right a jo
    have ka := Nat.mul_le_mul_right a ko
    apply v (by intro i; fin_cases i <;> simp [height] at * <;> omega)
    refine ⟨6,?_⟩
    have z := congrArg (· * a) len
    simp only [Nat.add_mul] at z
    simp [Fin.sum_univ_two,height] at *
    omega
  · exact lift_sum (by decide) cert_two xp xs fx (free _ (by decide) (by decide)) y ya hy
  · exact lift_sum (by decide) cert_three xp xs fx (free _ (by decide) (by decide)) y ya hy

end Erdos13FourRow
end
section
namespace Erdos13FourRow
open Finset FullColumns
def allowed (m : Fin 5) (A : Finset ℕ) (a x : ℕ) := ∀ i : Fin 4,
  i.val≠m.val → height i*a+x∈A

end Erdos13FourRow
end
section
namespace Erdos13FourRow
open Finset FullColumns OMA.Erdos13StrongResidues
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem packing {a : ℕ} {A Q F : Finset ℕ} (ap : 0<a) (ha : a∈A)
    (strong : ∀ j,0<j → j≤3 → Free j A)
    (off : ∀ y∈Q,y<a) (occ : ∀ y∈Q,almost A a y)
    (sm : ∀ x∈F,0<x ∧ 5*x<a) (allrow : ∀ x∈F,full A a x) :
    3*Q.card+F.card+1≤a := by
  classical
  let : NeZero a := ⟨ap.ne'⟩
  let R := Q.image (fun y : ℕ => (y : ZMod a))
  let T := F.image (fun x : ℕ => ((5*x : ℕ) : ZMod a))
  let S := (3 : ℕ) • insert 0 R
  have read {j : ℕ} {z : ZMod a} (hz : z ∈ j • R) :
      ∃ y : Fin j → ℕ, (∀ i,y i∈Q) ∧ ((∑ i,y i : ℕ) : ZMod a)=z := by
    obtain ⟨v,hv⟩ := mem_nsmul.mp hz
    have pre (i : Fin j) : ∃ y∈Q,(y : ZMod a) = v i := mem_image.mp (v i).property
    choose y hy eq using pre
    exact ⟨y,hy,by simpa [Nat.cast_sum,eq,List.sum_ofFn] using hv⟩
  have nozero (j : ℕ) (jp : 0<j) (jl : j≤3) : (0 : ZMod a)∉ j • R := by
    intro hz
    obtain ⟨y,hy,eq⟩ := read hz
    have pre (i : Fin j) : ∃ b∈A, a<b ∧ (b : ZMod a)=(y i : ZMod a) := by
      obtain ⟨m,hm⟩ := occ _ (hy i)
      let k : Fin 4 := if m=2 then 3 else 2
      have km : k≠m := by
        by_cases v : m=2
        · simp [k,v]
        · simpa [k,v] using Ne.symm v
      have big : 2≤height k := by by_cases e : m=2 <;> simp [k,e,height]
      have le := Nat.mul_le_mul_right a big
      exact ⟨height k*a+y i,hm k km,by omega,by simp⟩
    choose b hb bl be using pre
    apply strong j jp jl a ha b hb bl
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_sum,be] using (show (∑ i,(y i : ZMod a))=0 by simpa only [Nat.cast_sum] using eq)
  have sep : Disjoint S T := disjoint_left.mpr (by
    intro z hz ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨j,jl,hj⟩ := some_nonzero_summands R 3 hz
    rcases j with _|j
    · have eqz : ((5*x : ℕ) : ZMod a)=0 := by simpa using hj
      have div := (ZMod.natCast_eq_zero_iff _ _).mp eqz
      have small := (sm x hx).2
      exact (Nat.not_dvd_of_pos_of_lt (by have := (sm x hx).1; omega) small) div
    · obtain ⟨y,hy,eq⟩ := read hj
      exact avoid_sum (by omega) jl (sm x hx).1 (sm x hx).2 (allrow x hx) strong y
        (fun i=>off _ (hy i)) (fun i=>occ _ (hy i)) ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq))
  have cR : R.card=Q.card := card_image_of_injOn (by
    intro x hx y hy eq
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (off x hx),Nat.mod_eq_of_lt (off y hy)] using congrArg ZMod.val eq)
  have cT : T.card=F.card := card_image_of_injOn (by
    intro x hx y hy eq
    have e := congrArg ZMod.val eq
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (sm x hx).2,Nat.mod_eq_of_lt (sm y hy).2] at e
    omega)
  have big := growth_without_short_zero R (by decide : 0<3) nozero
  have cap := (S∪T).card_le_univ
  rw [card_union_of_disjoint sep,ZMod.card,cT] at cap
  change 3*R.card+1≤S.card at big
  omega

end Erdos13FourRow
end
section
namespace Erdos13OddCores
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma odd_window (A : Finset ℕ) {v w : ℕ} (window : A⊆Ioc v (v+w))
    (odd : ∀ x∈A,x%2=1) : 2*A.card≤w+1 := by
  classical
  let f (x : ℕ) := (x-v-1)/2
  have inc : A.image f⊆range ((w+1)/2) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hn
    have h:=mem_Ioc.mp (window hx)
    apply mem_range.mpr
    dsimp [f]
    omega
  have count := card_le_card inc
  rw [card_image_of_injOn,card_range] at count
  · omega
  · intro x hx y hy eq
    have ox:=odd x hx
    have oy:=odd y hy
    have bx:=mem_Ioc.mp (window hx)
    have by':=mem_Ioc.mp (window hy)
    change (x-v-1)/2=(y-v-1)/2 at eq
    omega

def flip (p x : ℕ) := 2*((x-(p/2+1))/p+1)*p-x

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private lemma flip_block {p j x : ℕ} (po : p%2=1)
    (range : p/2+j*p<x ∧ x≤p/2+(j+1)*p) :
    p/2+j*p<flip p x ∧ flip p x≤p/2+(j+1)*p ∧ x+flip p x=2*((j+1)*p) := by
  have pp : 0<p := by omega
  have lo : j*p≤x-(p/2+1) := by omega
  have hi : x-(p/2+1)<(j+1)*p := by omega
  have val : (x-(p/2+1))/p=j := Nat.div_eq_of_lt_le lo hi
  dsimp [flip]
  rw [val,Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  rw [Nat.add_mul,Nat.one_mul] at range
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private lemma locate {p k x : ℕ} (pp : 0<p) (bounds : p/2<x ∧ x≤p/2+k*p) :
    ∃ j<k, p/2+j*p<x ∧ x≤p/2+(j+1)*p := by
  let j:=(x-(p/2+1))/p
  have left : j*p≤x-(p/2+1) := Nat.div_mul_le_self _ _
  have right : x-(p/2+1)<(j+1)*p := by simpa [Nat.add_mul] using (Nat.lt_div_mul_add (a:=x-(p/2+1)) pp)
  have jk : j<k := by
    apply (Nat.div_lt_iff_lt_mul pp).mpr
    omega
  exact ⟨j,jk,by omega,by omega⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem midpoint_capacity {p k : ℕ} (po : p%2=1) (A : Finset ℕ)
    (window : A⊆Ioc (p/2) (p/2+k*p)) (odd : ∀ x∈A,x%2=1)
    (apart : ∀ x∈A,∀ y∈A,¬p∣x+y) : 4*A.card≤k*p+1 := by
  classical
  have info (x : ℕ) (hx : x∈A) : flip p x∈Ioc (p/2) (p/2+k*p) ∧
      flip p x%2=1 ∧ p∣x+flip p x ∧ flip p (flip p x)=x := by
    obtain ⟨j,jk,low,up⟩:=locate (by omega : 0<p) (mem_Ioc.mp (window hx))
    obtain ⟨lo,hi,eq⟩:=flip_block po ⟨low,up⟩
    have w:=Nat.mul_le_mul_right p (show j+1≤k by omega)
    have rev:=(flip_block po (x:=flip p x) ⟨lo,hi⟩).2.2
    refine ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by have ox:=odd x hx;omega,?_,by omega⟩
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  let F:=A.image (flip p)
  have df : Disjoint A F := by
    apply disjoint_left.mpr
    intro y hy hf
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hf
    exact apart x hx _ hy (info x hx).2.2.1
  have fc : F.card=A.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    rw [←(info x hx).2.2.2,←(info y hy).2.2.2,eq]
  have fw : F⊆Ioc (p/2) (p/2+k*p) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    exact (info x hx).1
  have os : ∀x∈A∪F,x%2=1 := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact odd x h
    · obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      exact (info y hy).2.1
  have n:=odd_window _ (union_subset window fw) os
  rw [card_union_of_disjoint df,fc] at n
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem resonant_capacity {p N : ℕ} (po : p%2=1) (A : Finset ℕ)
    (window : A⊆Ioc (p/2) N) (odd : ∀ x∈A,x%2=1)
    (apart : ∀ x∈A,∀ y∈A,¬p∣x+y) :
    4*A.card+min (N%p) (p-N%p)≤N+4 := by
  classical
  let k:=N/p
  let b:=p/2+k*p
  let L:=A.filter (·≤b)
  let H:=A.filter (fun x=>¬x≤b)
  have pp : 0<p := by omega
  have dec : N%p+k*p=N := by simpa [k,Nat.mul_comm p] using Nat.mod_add_div N p
  have left:=midpoint_capacity po L (k:=k) (fun x hx=>mem_Ioc.mpr
    ⟨(mem_Ioc.mp (window (mem_filter.mp hx).1)).1,(mem_filter.mp hx).2⟩)
    (fun x hx=>odd x (mem_filter.mp hx).1) (fun x hx y hy=>apart x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  have right:=odd_window (v:=b) (w:=N-b) H (fun x hx=> by
    obtain ⟨xm,hi⟩:=mem_filter.mp hx
    have up:=(mem_Ioc.mp (window xm)).2
    exact mem_Ioc.mpr ⟨by omega,by omega⟩) (fun x hx=>odd x (mem_filter.mp hx).1)
  have part : L.card+H.card=A.card := A.card_filter_add_card_filter_not _
  by_cases enough : N≤b
  · have e : H=∅ := filter_eq_empty_iff.mpr (fun x hx no=>no ((mem_Ioc.mp (window hx)).2.trans enough))
    rw [e,card_empty] at part
    dsimp [b] at enough
    omega
  · have rem:=Nat.mod_lt N pp
    have half : 2*(p/2)+1=p := by omega
    have dist:=min_le_right (N%p) (p-N%p)
    have plus : N-b+b=N := Nat.sub_add_cancel (by omega)
    dsimp only [b] at right enough plus
    omega

end Erdos13OddCores
end
section
namespace Erdos13OddCores
open Finset FullColumns
def core (x : ℕ) := if x%2=0 then x/2 else x

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma core_spec {x : ℕ} (h : ¬4∣x) : (core x)%2=1 ∧ (x=core x ∨ x=2*core x) := by
  unfold core
  split <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private lemma forbid_two {a x y : ℕ} {A : Finset ℕ} (ha : a∈A) (hx : x∈A) (hy : y∈A)
    (xl : a<x) (yl : a<y) (free : Free 2 A) : ¬a∣x+y := by
  intro dv
  apply free a ha ![x,y] (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using dv

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private lemma forbid_mixed {a x y : ℕ} {A : Finset ℕ} (ha : a∈A) (hx : x∈A) (hy : y∈A)
    (xl : a<x) (yl : a<y) (free : Free 3 A) : ¬a∣2*x+y := by
  intro dv
  apply free a ha ![x,x,y] (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_three,two_mul,Nat.add_assoc] using dv

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem core_apart {a x y : ℕ} {A : Finset ℕ} (ha : a∈A) (hx : x∈A) (hy : y∈A)
    (xl : a<x) (yl : a<y) (aa : ¬4∣a) (xx : ¬4∣x) (yy : ¬4∣y)
    (pairs : Free 2 A) (triples : Free 3 A) : ¬core a∣core x+core y := by
  intro dvd
  have ao:=core_spec aa
  have xo:=core_spec xx
  have yo:=core_spec yy
  let s:=core x+core y
  change core a∣s at dvd
  have double : a∣2*s := by
    rcases ao.2 with h|h
    · exact h ▸ dvd_mul_of_dvd_right dvd 2
    · exact h ▸ Nat.mul_dvd_mul_left 2 dvd
  have single : a∣s := by
    rcases ao.2 with h|h
    · exact h ▸ dvd
    · have se : 2∣s := by dsimp [s]; omega
      exact h ▸ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ao.1)).mul_dvd_of_dvd_of_dvd se dvd
  rcases xo.2 with xone|xtwo <;> rcases yo.2 with yone|ytwo
  · apply forbid_two ha hx hy xl yl pairs
    exact (show x+y=s by dsimp [s];omega) ▸ single
  · apply forbid_mixed ha hx hy xl yl triples
    exact (show 2*x+y=2*s by dsimp [s];omega) ▸ double
  · apply forbid_mixed ha hy hx yl xl triples
    exact (show 2*y+x=2*s by dsimp [s];omega) ▸ double
  · apply forbid_two ha hx hy xl yl pairs
    exact (show x+y=2*s by dsimp [s];omega) ▸ double

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem folded_tail {a N : ℕ} (A : Finset ℕ) (sub : A⊆Icc 1 N) (ha : a∈A) (aa : ¬4∣a)
    (pairs : Free 2 A) (triples : Free 3 A) :
    let p:=core a
    4*(A.filter (fun x=>a<x ∧ ¬4∣x)).card+min (N%p) (p-N%p)≤N+4 := by
  classical
  let P:=A.filter (fun x=>a<x ∧ ¬4∣x)
  let B:=P.image core
  have member {x} (hx : x∈P) := (mem_filter.mp hx)
  have apo:=(core_spec aa).1
  have window : B⊆Ioc ((core a)/2) N := by
    intro n hn
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hn
    have h:=member hx
    have b:=mem_Icc.mp (sub h.1)
    have s:=(core_spec h.2.2).2
    have t:=(core_spec aa).2
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have odd (z : ℕ) (hz : z∈B) : z%2=1 := by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
    exact (core_spec (member hx).2.2).1
  have no (u : ℕ) (hu : u∈B) (v : ℕ) (hv : v∈B) : ¬core a∣u+v := by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
    have X:=member hx
    have Y:=member hy
    exact core_apart ha X.1 Y.1 X.2.1 Y.2.1 aa X.2.2 Y.2.2 pairs triples
  have inject : Set.InjOn core P := by
    intro x hx y hy eq
    have X:=member hx
    have Y:=member hy
    have obs (u v : ℕ) (uA : u∈A) (vA : v∈A) (uv : u<v) (val : v=2*u) : False := by
      apply forbid_two uA vA vA uv uv pairs
      exact val ▸ (show u∣2*u+2*u from dvd_add (dvd_mul_left ..) (dvd_mul_left ..))
    rcases (core_spec X.2.2).2 with u|u <;> rcases (core_spec Y.2.2).2 with v|v
    all_goals first | omega | exact False.elim (obs x y X.1 Y.1 (by omega) (by omega)) |
      exact False.elim (obs y x Y.1 X.1 (by omega) (by omega))
  have cnt : B.card=P.card := card_image_of_injOn inject
  have fit:=resonant_capacity apo B window odd no
  rw [cnt] at fit
  exact fit

end Erdos13OddCores
end
section
namespace Erdos13OddColumns
open Finset FullColumns
def halfIndex (a x : ℕ) := if x%2=1 then (x-a)/2 else x/2

def offset (a x : ℕ) := halfIndex a x%a

def layer (a x : ℕ) := 2*(halfIndex a x/a)+x%2

def offsets (a : ℕ) (H : Finset ℕ) := H.image (offset a)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma coordinates {a x : ℕ} (ao : a%2=1) (gt : a<x) :
    layer a x*a+2*offset a x=x := by
  have eq:=Nat.mod_add_div (halfIndex a x) a
  have scale : 2*halfIndex a x+x%2*a=x := by
    dsimp [halfIndex]
    split
    · rename_i one
      rw [one,Nat.one_mul];omega
    · rename_i other
      have zero : x%2=0 := by omega
      rw [zero,Nat.zero_mul];omega
  dsimp only [offset,layer]
  nlinarith only [eq,scale]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma offset_mod {a x : ℕ} (ao : a%2=1) (gt : a<x) : x ≡ 2*offset a x [MOD a] := by
  calc x ≡ layer a x*a+2*offset a x [MOD a] := (coordinates ao gt).symm ▸ Nat.ModEq.refl _
       _ ≡ 2*offset a x [MOD a] := by simp [Nat.ModEq,Nat.add_mod]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma offset_mem {a : ℕ} {H : Finset ℕ} (ap : 0<a) {t : ℕ} (ht : t∈offsets a H) : t<a := by
  obtain ⟨x,hx,rfl⟩:=mem_image.mp ht
  exact Nat.mod_lt _ ap

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem offset_capacity {r a : ℕ} (rp : 0<r) (ao : a%2=1) (A H : Finset ℕ)
    (ha : a∈A) (inc : H⊆A.filter (a<·)) (strong : ∀j,0<j → j≤r → Free j A) :
    r*(offsets a H).card+1≤a := by
  have ap : 0<a := by omega
  have cap:=OMA.Erdos13StrongResidues.tail_bound rp ap ha strong
  have le : (offsets a H).card≤((A.filter (a<·)).image (·%a)).card := by
    apply card_le_card_of_injOn (fun t=>2*t%a)
    · intro t ht
      obtain ⟨x,hx,rfl⟩:=mem_image.mp ht
      have gt:=(mem_filter.mp (inc hx)).2
      change 2*offset a x%a∈_
      rw [←(show x%a=2*offset a x%a from offset_mod ao gt)]
      exact mem_image_of_mem (·%a) (inc hx)
    · intro t ht u hu eq
      have cop:=Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ao)
      have h:=Nat.ModEq.cancel_left_of_coprime cop.symm (show 2*t ≡ 2*u [MOD a] from eq)
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt (offset_mem ap ht),Nat.mod_eq_of_lt (offset_mem ap hu)] using h
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left r le) 1).trans cap

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma triple_apart {a : ℕ} (ao : a%2=1) (A H : Finset ℕ)
    (ha : a∈A) (inc : H⊆A.filter (a<·)) (f : Free 3 A)
    {u v t : ℕ} (uu : u∈offsets a H) (vv : v∈offsets a H) (tt : t∈offsets a H) :
    u+v+t≠a := by
  obtain ⟨x,hx,rfl⟩:=mem_image.mp uu
  obtain ⟨y,hy,rfl⟩:=mem_image.mp vv
  obtain ⟨z,hz,rfl⟩:=mem_image.mp tt
  have X:=mem_filter.mp (inc hx)
  have Y:=mem_filter.mp (inc hy)
  have Z:=mem_filter.mp (inc hz)
  intro eq
  apply f a ha ![x,y,z] (by intro i;fin_cases i <;> first | exact X.1 | exact Y.1 | exact Z.1)
    (by intro i;fin_cases i <;> first | exact X.2 | exact Y.2 | exact Z.2)
  rw [Fin.sum_univ_three]
  change a∣x+y+z
  refine ⟨layer a x+layer a y+layer a z+2,?_⟩
  nlinarith only [eq,coordinates ao X.2,coordinates ao Y.2,coordinates ao Z.2]

end Erdos13OddColumns
end
section
namespace Erdos13OddColumns
open Finset FullColumns
def rowCode (t w : ℕ) := if t%2=1 then w-w/4-1 else w-(w+2)/4

def missingRow (t : ℕ) := if t%2=1 then 0 else 2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma row_inj {t u v : ℕ} (up : u%4≠missingRow t) (vp : v%4≠missingRow t)
    (same : rowCode t u=rowCode t v) : u=v := by
  by_cases odd : t%2=1 <;> simp only [rowCode,missingRow,odd,if_true,if_false] at * <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma row_allowed {a t w : ℕ} (ao : a%2=1) (ok : (w*a+2*t)%4≠2) : w%4≠missingRow t := by
  intro eq
  rw [Nat.add_mod,Nat.mul_mod w a] at ok
  have t4 : 2*t%4=2*(t%2) := by omega
  rw [t4,eq] at ok
  rcases (show a%4=1 ∨ a%4=3 by omega) with a4|a4 <;>
    by_cases tt : t%2=1 <;> simp [missingRow,tt,a4] at ok <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma row_endpoints {a k s t w : ℕ} (_ap : 0<a) (short : 2*s<a) (lo : a<w*a+2*t)
    (hi : w*a+2*t≤(2*k+1)*a+2*s) :
    w≤2*k+1 ∧ (w=2*k+1 → t≤ s) ∧ (w=0 → a<2*t) ∧ (w=2*k → 2*t≤a+2*s) := by
  have maxw : w≤2*k+1 := by
    by_contra! big
    have p:=Nat.mul_le_mul_right a (show 2*k+2≤w by omega)
    nlinarith only [p,hi,short,Nat.zero_le t]
  refine ⟨maxw,fun eq=>by rw [eq] at hi;omega,fun eq=>by simpa [eq] using lo,fun eq=>?_⟩
  rw [eq] at hi
  nlinarith only [hi]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma layer_odd_k {a s l t w : ℕ} (short : 2*s<a) (allow : w%4≠missingRow t)
    (wm : w≤2*(2*l+1)+1) (last : w=2*(2*l+1)+1 → t≤ s) (zero : w=0 → a<2*t) :
    rowCode t w ∈ Ico (if t%2=0 ∧ 2*t≤a then 1 else 0)
      ((if t%2=0 ∧ 2*t≤a then 1 else 0)+3*l+2+(if t≤ s ∧ t%2=1 then 1 else 0)) := by
  apply mem_Ico.mpr
  by_cases odd : t%2=1
  · simp [missingRow,rowCode,odd] at allow ⊢
    split_ifs <;> omega
  · have ev : t%2=0 := by omega
    simp [missingRow,rowCode,ev] at allow ⊢
    split_ifs <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma layer_even_k {a s l t w : ℕ} (short : 2*s<a) (allow : w%4≠missingRow t)
    (wm : w≤2*(2*l)+1) (last : w=2*(2*l)+1 → t≤ s) (zero : w=0 → a<2*t)
    (pen : w=2*(2*l) → 2*t≤a+2*s) :
    rowCode t w ∈ Ico (if t%2=0 ∧ 2*t≤a then 1 else 0)
      ((if t%2=0 ∧ 2*t≤a then 1 else 0)+3*l+
        (if t≤ s ∨ (t%2=0 ∧ a<2*t ∧ 2*t≤a+2*s) then 1 else 0)) := by
  apply mem_Ico.mpr
  by_cases odd : t%2=1
  · simp [missingRow,rowCode,odd] at allow ⊢
    split_ifs <;> omega
  · have ev : t%2=0 := by omega
    simp [missingRow,rowCode,ev] at allow ⊢
    split_ifs <;> omega

end Erdos13OddColumns
end
section
namespace Erdos13OddColumns
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem row_sum {a k s b : ℕ} (ao : a%2=1) (short : 2*s<a) (H : Finset ℕ)
    (fit : H⊆Ioc a ((2*k+1)*a+2*s)) (avoid : ∀x∈H,x%4≠2)
    (P : ℕ→Prop) [DecidablePred P] (witness : ∀ t w, w%4≠missingRow t →
       w≤2*k+1 → (w=2*k+1 → t≤ s) → (w=0 → a<2*t) → (w=2*k → 2*t≤a+2*s) →
       rowCode t w ∈ Ico (if t%2=0 ∧ 2*t≤a then 1 else 0)
           ((if t%2=0 ∧ 2*t≤a then 1 else 0)+b+(if P t then 1 else 0))) :
    H.card≤b*(offsets a H).card+((offsets a H).filter P).card := by
  classical
  let T:=offsets a H
  have ap : 0<a := by omega
  have total:=card_eq_sum_card_fiberwise (s:=H) (t:=T) (f:=offset a) (fun x hx=>mem_image_of_mem _ hx)
  have one (t : ℕ) (ht : t∈T) : (H.filter (fun x=>offset a x=t)).card≤b+(if P t then 1 else 0) := by
    let lo : ℕ:=if t%2=0 ∧ 2*t≤a then 1 else 0
    let I:=Ico lo (lo+b+(if P t then 1 else 0))
    let F:=H.filter (fun x=>offset a x=t)
    have rep {x : ℕ} (hx : x∈F) : layer a x*a+2*t=x := by
      have e:=coordinates ao (mem_Ioc.mp (fit (mem_filter.mp hx).1)).1
      rwa [(mem_filter.mp hx).2] at e
    have allow {x : ℕ} (hx : x∈F) : layer a x%4≠missingRow t :=
      row_allowed ao (by rw [rep hx];exact avoid _ (mem_filter.mp hx).1)
    have le : F.card≤I.card := by
      apply card_le_card_of_injOn (fun x=>rowCode t (layer a x))
      · intro x hx
        have h:=mem_Ioc.mp (fit (mem_filter.mp hx).1)
        have re:=rep hx
        have z:=row_endpoints ap short (by rw [re];exact h.1 : a<layer a x*a+2*t)
          (by rw [re];exact h.2 : layer a x*a+2*t≤(2*k+1)*a+2*s)
        exact witness t _ (allow hx) z.1 z.2.1 z.2.2.1 z.2.2.2
      · intro x hx y hy eq
        have w:=row_inj (allow hx) (allow hy) eq
        rw [←rep hx,←rep hy,w]
    change F.card≤_
    dsimp only [I] at le
    rw [Nat.card_Ico] at le
    omega
  have le:=Finset.sum_le_sum one
  rw [sum_add_distrib] at le
  simp only [sum_const,nsmul_eq_mul,sum_boole] at le
  change H.card≤b*T.card+(T.filter P).card
  rw [total,Nat.mul_comm b]
  exact le

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem odd_rows {a s l : ℕ} (ao : a%2=1) (short : 2*s<a) (H : Finset ℕ)
    (fit : H⊆Ioc a ((2*(2*l+1)+1)*a+2*s)) (avoid : ∀x∈H,x%4≠2) :
    2*H.card≤(6*l+4)*(offsets a H).card+s+2 := by
  let T:=offsets a H
  let G:=T.filter (fun t=>t≤ s ∧ t%2=1)
  have count:=row_sum (b:=3*l+2) ao short H fit avoid (fun t=>t≤ s ∧ t%2=1)
    (fun t w allow hi last low _=>layer_odd_k short allow hi last low)
  change H.card≤(3*l+2)*T.card+G.card at count
  have cap:=Erdos13OddCores.odd_window G (v:=0) (w:=s) (fun t ht=>by
    obtain ⟨_,le,odd⟩:=mem_filter.mp ht;exact mem_Ioc.mpr ⟨by omega,by omega⟩)
    (fun t ht=>(mem_filter.mp ht).2.2)
  change 2*H.card≤(6*l+4)*T.card+s+2
  nlinarith only [count,cap]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem even_rows {a s l : ℕ} (ao : a%2=1) (short : 2*s<a) (H : Finset ℕ)
    (fit : H⊆Ioc a ((2*(2*l)+1)*a+2*s)) (avoid : ∀x∈H,x%4≠2) :
    let T:=offsets a H
    H.card≤3*l*T.card+(T.filter (fun t=>t≤ s ∨ (t%2=0 ∧ a<2*t ∧ 2*t≤a+2*s))).card := by
  exact row_sum (b:=3*l) ao short H fit avoid _ (fun t w allow hi last low pen=>
    layer_even_k short allow hi last low pen)

end Erdos13OddColumns
end
section
namespace Erdos13OddColumns
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma nonzero_offsets {a : ℕ} (ao : a%2=1) (A H : Finset ℕ) (ha : a∈A)
    (inc : H⊆A.filter (a<·)) (f : Free 1 A) : ∀ t∈offsets a H,0<t := by
  intro t ht
  obtain ⟨x,hx,rfl⟩:=mem_image.mp ht
  have hm:=mem_filter.mp (inc hx)
  apply Nat.pos_of_ne_zero
  intro z
  have d:=offset_mod ao hm.2
  rw [z,Nat.mul_zero] at d
  apply f a ha (fun _=>x) (fun _=>hm.1) (fun _=>hm.2)
  simpa using Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using d)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem odd_count {a k s : ℕ} (ao : a%2=1) (lt : s<a) (H : Finset ℕ)
    (fit : H⊆Ioc a ((2*k+1)*a+2*s)) :
    (H.filter (fun x=>x%2=1)).card≤k*(offsets a H).card+((offsets a H).filter (·≤ s)).card := by
  let O:=H.filter (fun x=>x%2=1)
  let T:=offsets a H
  let U:=T.filter (·≤ s)
  let B:=O.image (halfIndex a)
  have jj {x : ℕ} (hx : x∈O) : a+2*halfIndex a x=x := by
    obtain ⟨h,odd⟩:=mem_filter.mp hx
    have gt:=(mem_Ioc.mp (fit h)).1
    dsimp [halfIndex];rw [if_pos odd];omega
  have size : B.card=O.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    change halfIndex a x=halfIndex a y at eq
    have l:=jj hx;have h:=jj hy;omega
  have info {n : ℕ} (hn : n∈B) : 0<n ∧ n≤k*a+s ∧ n%a∈T := by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hn
    have b:=mem_Ioc.mp (fit (mem_filter.mp hx).1)
    have e:=jj hx
    exact ⟨by omega,by nlinarith only [e,b.2],mem_image_of_mem _ (mem_filter.mp hx).1⟩
  let I:=B.filter (·≤k*a)
  let J:=B.filter (fun n=>¬n≤k*a)
  have part : I.card+J.card=B.card := B.card_filter_add_card_filter_not _
  have win : I⊆Ico 1 (1+(k*a+0)) := by
    intro n hn;obtain ⟨mem,le⟩:=mem_filter.mp hn
    exact mem_Ico.mpr ⟨(info mem).1,by omega⟩
  have i:=Erdos13HalfOccupied.count_by_period a k 0 (by omega) T 1 I win
    (fun n hn=>(info (mem_filter.mp hn).1).2.2)
  simp only [Nat.zero_min,Nat.add_zero] at i
  have j : J.card≤U.card := by
    apply card_le_card_of_injOn (fun n=>n-k*a)
    · intro n hn
      obtain ⟨mem,gt⟩:=mem_filter.mp hn
      obtain ⟨pos,ub,tm⟩:=info mem
      have eq : k*a+(n-k*a)=n := by omega
      have mo : n%a=n-k*a := by
        conv_lhs => rw [←eq]
        have h : (k*a)%a=0 := by simp
        rw [Nat.add_mod,h,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
      change n-k*a∈U
      apply mem_filter.mpr
      exact ⟨by rw [←mo];exact tm,show n-k*a≤ s by omega⟩
    · intro x hx y hy eq
      have px:=(mem_filter.mp hx).2
      have py:=(mem_filter.mp hy).2
      change x-k*a=y-k*a at eq
      omega
  change O.card≤k*T.card+U.card
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma secondary_empty {a s : ℕ} (T : Finset ℕ) (pos : ∀t∈T,0<t) (bound : ∀t∈T,t<a)
    (short : 3*s<a) (occupied : a+2*s+12≤6*(T.filter (·≤ s)).card)
    (triple : ∀u∈T,∀v∈T,∀t∈T,u+v+t≠a) :
    ∀t∈T, a<2*t → 2*t≤a+2*s → False := by
  let U:=T.filter (·≤ s)
  have fit : U⊆Icc 1 s := fun t ht=>mem_Icc.mpr ⟨pos t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  let d:=(Icc 1 s\U).card
  have cover:=card_sdiff_add_card_eq_card fit
  simp only [Nat.card_Icc,Nat.add_one_sub_one] at cover
  change d+U.card=s at cover
  change a+2*s+12≤6*U.card at occupied
  intro t ht low hi
  have ta:=bound t ht
  obtain ⟨u,hu,v,hv,eq⟩:=OMA.R_Erdos13_erdos_13_variants_general_R1.pair_of_few_holes U
    (L:=1) (U:=s) (h:=d) (s:=a-t) le_rfl (by omega) (by omega)
  exact triple u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 t ht (by omega)

end Erdos13OddColumns
end
section
namespace Erdos13ColumnModulo
open Finset FullColumns OMA.Erdos13ManyLayers
def localGain (r : ℕ) := 48*r*r*(r+1)

def gain (r : ℕ) := 48*r*r*(r+1)*(r+1)

end Erdos13ColumnModulo
end
section
namespace Erdos13ColumnModulo
open Finset FullColumns
def shellWeight (r : ℕ) := 2*(localGain r*(r+1)+1)

end Erdos13ColumnModulo
end
section
namespace Erdos13OddCores
open Finset FullColumns
def levelOne (A : Finset ℕ) := A.filter (fun x=>x%4=2)

end Erdos13OddCores
end
section
namespace Erdos13ExtraRow
open Finset
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem choose_pair {r t : ℕ} (hr : 4≤r) (lo : 6≤t) (hi : t≤2*r) (m n : ℕ) :
    ∃ a b : ℕ, 2≤a ∧ a≤r+1 ∧ a≠m ∧ 2≤b ∧ b≤r+1 ∧ b≠n ∧ a+b=t := by
  let a := max 2 (t-(r+1))
  have room : 2≤a ∧ a+2≤r+1 ∧ a+4≤t ∧ t≤a+(r+1) := by dsimp [a]; omega
  by_cases x : a≠m ∧ t-a≠n
  · exact ⟨a,t-a,room.1,by omega,x.1,by omega,by omega,x.2,by omega⟩
  by_cases y : a+1≠m ∧ t-(a+1)≠n
  · exact ⟨a+1,t-(a+1),by omega,by omega,y.1,by omega,by omega,y.2,by omega⟩
  exact ⟨a+2,t-(a+2),by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem central_heights {r n : ℕ} (hr : 4≤r) (hn : 2≤n) :
    ∀ (m : Fin n → ℕ) (t : ℕ), 3*n≤t → t≤r*n →
      ∃ b : Fin n → ℕ, (∀ i,2≤b i ∧ b i≤r+1 ∧ b i≠m i) ∧ (∑ i,b i)=t := by
  induction n,hn using Nat.le_induction with
  | base =>
    intro m t lo hi
    obtain ⟨a,b,al,au,am,bl,bu,bn,eq⟩ := choose_pair hr (by omega) (by omega) (m 0) (m 1)
    exact ⟨![a,b],by intro i; fin_cases i; exact ⟨al,au,am⟩; exact ⟨bl,bu,bn⟩,by simpa [Fin.sum_univ_two] using eq⟩
  | succ n hn ih =>
    intro m t lo hi
    let l := if m 0=2 then 3 else 2
    let h := if m 0=r then r+1 else r
    have sl : 2≤l ∧ l≤3 ∧ l≠m 0 := by dsimp [l]; split <;> omega
    have sh : r≤h ∧ h≤r+1 ∧ h≠m 0 := by dsimp [h]; split <;> omega
    have bridge : 3*n+(r+1)≤r*n+3 := by
      have e := Nat.sub_add_cancel (show 3≤r by omega)
      have z := congrArg (· * n) e
      have q := Nat.mul_le_mul_left (r-3) hn
      nlinarith only [z,q,e,hr]
    let k := if t≤r*n+l then l else h
    have sk : 2≤k ∧ k≤r+1 ∧ k≠m 0 ∧ 3*n≤t-k ∧ t-k≤r*n ∧ k+(t-k)=t := by
      rw [Nat.mul_succ] at hi lo
      dsimp [k]; split <;> omega
    obtain ⟨b,hb,eq⟩ := ih (fun i=>m i.succ) (t-k) sk.2.2.2.1 sk.2.2.2.2.1
    refine ⟨Fin.cons k b,fun i=>Fin.cases (by simpa using And.intro sk.1 (And.intro sk.2.1 sk.2.2.1))
      (fun j=>by simpa using hb j) i,?_⟩
    simpa [Fin.sum_univ_succ,eq] using sk.2.2.2.2.2

end Erdos13ExtraRow
end
section
namespace Erdos13ExtraRow
open Finset FullColumns
def full (r : ℕ) (A : Finset ℕ) (a x : ℕ) :=
  ∀ i∈Icc 1 (r+1),i*a+x∈A

def almost (r : ℕ) (A : Finset ℕ) (a x : ℕ) :=
  ∃ m : ℕ,∀ i∈Icc 1 (r+1),i≠m → i*a+x∈A

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem small_multiple {r n a x : ℕ} {A : Finset ℕ} (hr : 4≤r)
    (np : 0<n) (nr : n≤r) (xp : 0<x) (xs : (4*r-1)*x<a) (fx : full r A a x)
    (free : Free r A) (y : Fin n → ℕ) (ya : ∀ i,y i<a) (hy : ∀ i,almost r A a (y i)) :
    ¬(∑ i,y i) ≡ (4*r-1)*x [MOD a] := by
  classical
  intro rel
  let k := 4*r-1
  let p := (univ.filter fun i=>x<y i).card
  have upper : (∑ i,y i)<k*x+p*a := by
    have pt (i : Fin n) : y i≤(if x<y i then a else 0)+x := by
      have yi := ya i
      split <;> omega
    have lim := sum_le_sum fun i (_ : i∈(univ : Finset (Fin n)))=>pt i
    simp only [sum_add_distrib,sum_ite,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at lim
    change (∑ i,y i)≤p*a+n*x at lim
    have diff := Nat.mul_lt_mul_of_pos_right (show n<k by dsimp [k]; omega) xp
    omega
  let c := (∑ i,y i)/a
  have eq : c*a+k*x=∑ i,y i := by
    have h := Nat.div_add_mod (∑ i,y i) a
    rw [show (∑ i,y i)%a=k*x from Eq.trans rel (Nat.mod_eq_of_lt xs)] at h
    simpa only [c,Nat.mul_comm a] using h
  have pc := Nat.lt_of_mul_lt_mul_right (show c*a<p*a by omega)
  have pn : p≤n := by simpa [p] using card_filter_le (s:=(univ : Finset (Fin n))) (fun i=>x<y i)
  let l := r-n
  have nl : n+l=r := Nat.add_sub_of_le nr
  choose m hm using hy
  let masks : Fin (n+l) → ℕ := Fin.append m (fun _ : Fin l=>r+1)
  have square := Nat.mul_le_mul_right r hr
  obtain ⟨v,hv,tot⟩ := central_heights hr (n:=n+l) (by omega) masks (k-c)
    (by dsimp [k]; omega) (by rw [nl]; exact ((Nat.sub_le k c).trans (Nat.sub_le (4*r) 1)).trans square)
  let b (i : Fin n) := v (Fin.castAdd l i)
  let e (i : Fin l) := v (Fin.natAdd n i)
  have hb (i : Fin n) : 2≤b i ∧ b i≤r+1 ∧ b i≠m i := by simpa [b,masks] using hv (Fin.castAdd l i)
  have he (i : Fin l) : 2≤e i ∧ e i≤r := by
    have h : 2≤e i ∧ e i≤r+1 ∧ e i≠r+1 := by simpa [e,masks] using hv (Fin.natAdd n i)
    omega
  have sum : (∑ i,b i)+(∑ i,e i)+c=k := by
    have s : (∑ i,b i)+(∑ i,e i)=k-c := by simpa only [Fin.sum_univ_add,b,e] using tot
    dsimp [k] at *
    omega
  let Y (i : Fin n) := b i*a+y i
  let E (i : Fin l) := (e i+1)*a+x
  let f := Fin.append Y E
  have base := fx 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  rw [Nat.one_mul] at base
  have occ (i) : f i∈A := Fin.addCases
    (fun j=>by simpa [f,Y] using hm j (b j) (mem_Icc.mpr ⟨(by have := (hb j).1; omega),(hb j).2.1⟩) (hb j).2.2)
    (fun j=>by simpa [f,E] using fx (e j+1) (mem_Icc.mpr ⟨by omega,by have := (he j).2; omega⟩)) i
  have xa : x<a := by have := Nat.le_mul_of_pos_left x (show 0<4*r-1 by omega); omega
  have bl (i : Fin n) : a+x<Y i := by
    have le := Nat.mul_le_mul_right a (hb i).1
    dsimp [Y]; omega
  have el (i : Fin l) : a+x<E i := by
    have le := Nat.mul_le_mul_right a (he i).1
    dsimp [E]; rw [Nat.add_mul,Nat.one_mul]; omega
  have big (i) : a+x<f i := Fin.addCases (fun j=>by simpa [f] using bl j) (fun j=>by simpa [f] using el j) i
  have fn : Free (n+l) A := by rw [nl]; exact free
  apply fn _ base f occ big
  refine ⟨k+l,?_⟩
  have scale := congrArg (·*a) sum
  simp only [Nat.add_mul] at scale
  simp [f,Fin.sum_univ_add,Y,E,sum_add_distrib,←sum_mul,Nat.add_mul]
  nlinarith only [scale,eq]

end Erdos13ExtraRow
end
section
namespace Erdos13ExtraRow
open Finset FullColumns OMA.Erdos13StrongResidues
open scoped Pointwise
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem packing {r a : ℕ} {A Q F : Finset ℕ} (hr : 4≤r) (ap : 0<a) (ha : a∈A)
    (strong : ∀ j,0<j → j≤r → Free j A)
    (off : ∀ y∈Q,y<a) (occ : ∀ y∈Q,almost r A a y)
    (sm : ∀ x∈F,0<x ∧ (4*r-1)*x<a) (allrow : ∀ x∈F,full r A a x) :
    r*Q.card+F.card+1≤a := by
  classical
  let : NeZero a := ⟨ap.ne'⟩
  let R := Q.image (fun y : ℕ => (y : ZMod a))
  let T := F.image (fun x : ℕ => (((4*r-1)*x : ℕ) : ZMod a))
  let S := r • insert 0 R
  have read {j : ℕ} {z : ZMod a} (hz : z ∈ j • R) :
      ∃ y : Fin j → ℕ, (∀ i,y i∈Q) ∧ ((∑ i,y i : ℕ) : ZMod a)=z := by
    obtain ⟨v,hv⟩ := mem_nsmul.mp hz
    have pre (i : Fin j) : ∃ y∈Q,(y : ZMod a) = v i := mem_image.mp (v i).property
    choose y hy eq using pre
    exact ⟨y,hy,by simpa [Nat.cast_sum,eq,List.sum_ofFn] using hv⟩
  have nozero (j : ℕ) (jp : 0<j) (jl : j≤r) : (0 : ZMod a)∉ j • R := by
    intro hz
    obtain ⟨y,hy,eq⟩ := read hz
    have pre (i : Fin j) : ∃ b∈A, a<b ∧ (b : ZMod a)=(y i : ZMod a) := by
      obtain ⟨m,hm⟩ := occ _ (hy i)
      let k := if m=2 then 3 else 2
      have km : k≠m := by dsimp [k]; split <;> omega
      have big : 2≤k ∧ k≤r+1 := by dsimp [k]; split <;> omega
      have le := Nat.mul_le_mul_right a big.1
      exact ⟨k*a+y i,hm k (mem_Icc.mpr ⟨by omega,big.2⟩) km,by omega,by simp⟩
    choose b hb bl be using pre
    apply strong j jp jl a ha b hb bl
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_sum,be] using (show (∑ i,(y i : ZMod a))=0 by simpa only [Nat.cast_sum] using eq)
  have sep : Disjoint S T := disjoint_left.mpr (by
    intro z hz ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨j,jl,hj⟩ := some_nonzero_summands R r hz
    rcases j with _|j
    · have eqz : (((4*r-1)*x : ℕ) : ZMod a)=0 := by simpa using hj
      have div := (ZMod.natCast_eq_zero_iff _ _).mp eqz
      have small := (sm x hx).2
      exact (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos (by omega) (sm x hx).1) small) div
    · obtain ⟨y,hy,eq⟩ := read hj
      exact small_multiple hr (by omega) jl (sm x hx).1 (sm x hx).2 (allrow x hx) (strong r (by omega) le_rfl) y
        (fun i=>off _ (hy i)) (fun i=>occ _ (hy i)) ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq))
  have cR : R.card=Q.card := card_image_of_injOn (by
    intro x hx y hy eq
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (off x hx),Nat.mod_eq_of_lt (off y hy)] using congrArg ZMod.val eq)
  have cT : T.card=F.card := card_image_of_injOn (by
    intro x hx y hy eq
    have e := congrArg ZMod.val eq
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (sm x hx).2,Nat.mod_eq_of_lt (sm y hy).2] at e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<4*r-1) e)
  have big := growth_without_short_zero R (by omega : 0<r) nozero
  have cap := (S∪T).card_le_univ
  rw [card_union_of_disjoint sep,ZMod.card,cT] at cap
  change r*R.card+1≤S.card at big
  rw [cR] at big
  omega

end Erdos13ExtraRow
end
section
namespace Erdos13ExtraRow
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem tail_bound (r : ℕ) (hr : 4≤r) : ∃ K : ℕ, ∀ {a D : ℕ} {A : Finset ℕ}, 0<a →
    (4*r-1)*D<a → a∈A → (∀ j,0<j → j≤r → Free j A) → (∀ x∈A,x≤(r+1)*a+D) →
    r*r*(A.filter (a<·)).card≤r*r*a+(r-1)*D+K*D.sqrt := by
  classical
  obtain ⟨K,limited⟩ := OMA.Erdos13Mixed.limited_sqrt_bound r (by omega)
  refine ⟨(r-1)*K,?_⟩
  intro a D A ap short ha strong top
  let B := A.filter (a<·)
  let R := B.image (·%a)
  let I := Icc 1 (r+1)
  let L (u : ℕ) := I.filter (fun i=>i*a+u∈B)
  let Q := R.filter (fun u=>r≤(L u).card)
  let F := R.filter (fun u=>r+1≤(L u).card)
  have qi : Q⊆R := filter_subset _ _
  have fi : F⊆R := filter_subset _ _
  have ci : I.card=r+1 := by simp [I]
  have inc (u) : L u⊆I := filter_subset _ _
  have ls (u) : (L u).card≤r+1 := ci ▸ card_le_card (inc u)
  have off (u) (hu : u∈R) : 0<u ∧ u<a := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨yes,lt⟩ := mem_filter.mp hb
    refine ⟨?_,Nat.mod_lt _ ap⟩
    by_contra! zero
    have dv := Nat.dvd_of_mod_eq_zero (show b%a=0 by omega)
    exact strong 1 (by decide) (by omega) a ha (fun _=>b) (fun _=>yes) (fun _=>lt) (by simpa using dv)
  have fx (u) (hu : u∈F) : full r A a u := by
    have eq : L u=I := eq_of_subset_of_card_le (inc u) (by rw [ci]; exact (mem_filter.mp hu).2)
    exact fun i hi=>(mem_filter.mp ((mem_filter.mp (show i∈L u from eq ▸ hi)).2)).1
  have us (u) (hu : u∈F) : u≤D := by
    have := top _ (fx u hu (r+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩))
    omega
  have qx (u) (hu : u∈Q) : almost r A a u := by
    have big := (mem_filter.mp hu).2
    by_cases whole : I⊆L u
    · exact ⟨0,fun i hi _=>(mem_filter.mp ((mem_filter.mp (whole hi)).2)).1⟩
    obtain ⟨m,mi,miss⟩ := not_subset.mp whole
    have incl : L u⊆I.erase m := fun i hi=>mem_erase.mpr ⟨fun e=>miss (e ▸ hi),inc u hi⟩
    have eh := card_erase_add_one mi
    have eq := eq_of_subset_of_card_le incl (by omega)
    exact ⟨m,fun i hi ne=>(mem_filter.mp ((mem_filter.mp (show i∈L u from eq ▸ mem_erase.mpr ⟨ne,hi⟩)).2)).1⟩
  have reserve := packing hr ap ha strong (fun u hu=>(off _ (qi hu)).2) qx
    (fun u hu=>⟨(off _ (fi hu)).1,(Nat.mul_le_mul_left _ (us _ hu)).trans_lt short⟩) fx
  have low := limited D F (fun u hu=>mem_Icc.mpr ⟨(off _ (fi hu)).1,us _ hu⟩)
    (limited_lifts (a:=a) (by omega : 0<r) (fun u hu j hj=>fx u hu j (mem_Icc.mpr
      ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (by omega)⟩)) (limited_of_free (strong r (by omega) le_rfl)))
  have rcap : r*R.card+1≤a := OMA.Erdos13StrongResidues.tail_bound (by omega) ap ha strong
  have da : D<a := (Nat.le_mul_of_pos_left D (by omega : 0<4*r-1)).trans_lt short
  have fiber (u : ℕ) : (B.filter (fun b=>b%a=u)).card≤(L u).card := by
    apply (card_le_card (t:=(L u).image (fun i=>i*a+u)) ?_).trans card_image_le
    intro b h
    obtain ⟨hb,mod⟩ := mem_filter.mp h
    obtain ⟨hA,ab⟩ := mem_filter.mp hb
    have lo := Nat.div_pos ab.le ap
    have up : b/a<r+2 := (Nat.div_lt_iff_lt_mul ap).mpr (by
      have := top _ hA
      rw [show r+2=(r+1)+1 by omega,Nat.add_mul,Nat.one_mul]
      omega)
    have be : b/a*a+u=b := by rw [←mod,Nat.div_add_mod']
    exact mem_image.mpr ⟨b/a,mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,by omega⟩,by rw [be]; exact hb⟩,be⟩
  have each (u) (hu : u∈R) : (B.filter (fun b=>b%a=u)).card≤(r-1)
      +(if u∈Q then 1 else 0)+(if u∈F then 1 else 0) := by
    have h := fiber u
    have l := ls u
    simp only [Q,F,mem_filter,hu,true_and]
    split_ifs <;> omega
  have cnt := sum_le_sum each
  rw [←card_eq_sum_card_image] at cnt
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_ite,filter_mem_eq_inter,
    inter_eq_right.mpr qi,inter_eq_right.mpr fi,Nat.mul_one,mul_zero,add_zero] at cnt
  have bc := Nat.mul_le_mul_left r cnt
  have rr := Nat.mul_le_mul_left (r-1) rcap
  have dec : r-1+1=r := by omega
  have ar := congrArg (·*a) dec
  have fr := congrArg (·*F.card) dec
  have first : r*B.card≤r*a+(r-1)*F.card := by nlinarith only [bc,rr,reserve,ar,fr,Nat.zero_le (r-1)]
  have last := Nat.mul_le_mul_left r first
  have cost := Nat.mul_le_mul_left (r-1) low
  change r*r*B.card≤r*r*a+(r-1)*D+(r-1)*K*D.sqrt
  nlinarith only [last,cost]

end Erdos13ExtraRow
end
section
namespace Erdos13ExtraRow
open Finset FullColumns OMA.Erdos13Universal Erdos13ColumnModulo
def weight (r : ℕ) := (2*r*r+1)*shellWeight r

def usable (r a : ℕ) : Prop := ∃ k : ℕ, 4*r-1≤k ∧ 2*k≤r*r+1 ∧ k.Coprime a

end Erdos13ExtraRow
end
section
namespace Erdos13OddColumns
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem ternary_columns {a k s : ℕ} (ao : a%2=1) (lt : s<a) (A H : Finset ℕ)
    (ha : a∈A) (inc : H⊆A.filter (a<·)) (fit : H⊆Ioc a ((2*k+1)*a+2*s))
    (avoid : ∀x∈H,x%4≠2) (strong : ∀j,0<j → j≤3 → Free j A)
    (mass : (2*k+1)*a+2*s+12≤6*(H.filter (fun x=>x%2=1)).card) :
    12*H.card+a≤3*((2*k+1)*a+2*s)+12 := by
  let T:=offsets a H
  let U:=T.filter (·≤ s)
  let h:=(H.filter (fun x=>x%2=1)).card
  change (2*k+1)*a+2*s+12≤6*h at mass
  have cap:=offset_capacity (by decide : 0<3) ao A H ha inc strong
  change 3*T.card+1≤a at cap
  have c:=odd_count ao lt H fit
  change h≤k*T.card+U.card at c
  have rk:=Nat.mul_le_mul_left k (show 3*T.card≤a by omega)
  have occ : a+2*s+12≤6*U.card := by nlinarith only [c,mass,rk]
  have ut : U.card≤T.card := card_le_card (filter_subset _ _)
  have short : 2*s<a := by omega
  have ap : 0<a := by omega
  have tq (x) (hx : x∈T) := offset_mem ap hx
  have pos:=nonzero_offsets ao A H ha inc (strong 1 (by decide) (by decide))
  let l:=k/2
  rcases (show k=2*l+1 ∨ k=2*l by dsimp [l];omega) with odd|even
  · rw [odd] at fit ⊢
    have bd:=odd_rows ao short H fit avoid
    change 2*H.card≤(6*l+4)*T.card+s+2 at bd
    nlinarith only [bd,Nat.mul_le_mul_left (6*l+4) (show 3*T.card≤a by omega)]
  · rw [even] at fit ⊢
    let F:=T.filter (fun t=>t≤ s ∨ (t%2=0 ∧ a<2*t ∧ 2*t≤a+2*s))
    have bd:=even_rows ao short H fit avoid
    change H.card≤3*l*T.card+F.card at bd
    have small : 6*F.card≤a+3*s := by
      by_cases big : a≤3*s
      · have fc : F.card≤T.card := card_le_card (filter_subset _ _)
        omega
      · have empty:=secondary_empty T pos tq (by omega : 3*s<a) occ
          (fun u hu v hv t ht=>triple_apart ao A H ha inc (strong 3 (by decide) (by decide)) hu hv ht)
        have cover : F⊆Icc 1 s := by
          intro t ht
          obtain ⟨mem,left|right⟩:=mem_filter.mp ht
          · exact mem_Icc.mpr ⟨pos t mem,left⟩
          · exact False.elim (empty t mem right.2.1 right.2.2)
        have fc:=card_le_card cover
        simp only [Nat.card_Icc,Nat.add_one_sub_one] at fc
        omega
    nlinarith only [bd,small,Nat.mul_le_mul_left l (show 3*T.card≤a by omega)]

end Erdos13OddColumns
end
section
namespace Erdos13OddColumns
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma strict_four : ∃ M C : ℕ, 0<M ∧ ∀ {N : ℕ} (A : Finset ℕ), A⊆Icc 1 N →
    (∀x∈A,4∣x) → Free 3 A → 4*(3*M+1)*A.card≤M*N+C := by
  obtain ⟨M,C,mp,global⟩:=OMA.Erdos13Universal.global_subreciprocal 3 (by decide)
  refine ⟨M,4*C,mp,?_⟩
  intro N A sub div free
  obtain ⟨B,bs,bf,card,_⟩:=Erdos13ProgressionCount.normalize (by decide : 0<4) A sub div free
  have h:=global (N/4) B bs bf
  nlinarith only [Nat.mul_le_mul_left (3*M+1) card,h,Nat.mul_le_mul_left M (Nat.div_mul_le_self N 4)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma odd_axes {m a : ℕ} (A : Finset ℕ) (sub : A⊆Icc 1 (4*m)) (ha : a∈A) (ao : a%2=1)
    (least : ∀x∈A,x%2=1 → a≤x) (avoid : ∀x∈A,x%4≠2) (strong : ∀j,0<j → j≤3 → Free j A) :
    let O:=A.filter (fun x=>x%2=1)
    let H:=A.filter (a<·)
    6*O.card≤4*m+a+7 ∧ (6*O.card≤4*m+20 ∨ 12*H.card+a≤12*m+15) := by
  let O:=A.filter (fun x=>x%2=1)
  let H:=A.filter (a<·)
  let B:=H.filter (fun x=>x%2=1)
  let L:=(4*m-a+1)/2
  let k:=L/a
  let s:=L%a
  let N:=(2*k+1)*a+2*s
  have ap : 0<a := by omega
  have an:=(mem_Icc.mp (sub ha)).2
  have de : k*a+s=L := by simpa [k,s,Nat.mul_comm a,Nat.add_comm] using Nat.mod_add_div L a
  have rnd : 4*m≤N ∧ N≤4*m+1 := by
    have z : N=a+2*L := by dsimp [N];nlinarith only [de]
    dsimp [L] at z
    omega
  have st : s<a := Nat.mod_lt _ ap
  have fit : H⊆Ioc a N := fun x hx=>mem_Ioc.mpr ⟨(mem_filter.mp hx).2,(mem_Icc.mp (sub (mem_filter.mp hx).1)).2.trans rnd.1⟩
  have Acover : O⊆insert a B := by
    intro x hx
    obtain ⟨xm,xo⟩:=mem_filter.mp hx
    rcases (least x xm xo).eq_or_lt with eq|gt
    · exact mem_insert.mpr (Or.inl eq.symm)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨xm,gt⟩,xo⟩)
  have op:=(card_le_card Acover).trans (card_insert_le ..)
  let T:=offsets a H
  have cap:=offset_capacity (by decide : 0<3) ao A H ha (Subset.rfl) strong
  change 3*T.card+1≤a at cap
  have odd:=odd_count ao st H fit
  change B.card≤k*T.card+(T.filter (·≤ s)).card at odd
  have sh : (T.filter (·≤ s)).card≤T.card := card_le_card (filter_subset _ _)
  have z : 6*O.card≤4*m+a+7 := by
    have u:=Nat.mul_le_mul_left k (show 3*T.card≤a by omega)
    dsimp only [N] at rnd
    nlinarith only [cap,u,sh,odd,op,rnd.2,Nat.zero_le s]
  change 6*O.card≤_ ∧ (_ ∨ 12*H.card+a≤_)
  refine ⟨z,?_⟩
  by_cases b : 6*O.card≤4*m+20
  · exact Or.inl b
  · right
    have large : N+12≤6*B.card := by omega
    have tail:=ternary_columns ao st A H ha Subset.rfl fit (fun x hx=>avoid _ (mem_filter.mp hx).1) strong large
    change 12*H.card+a≤3*N+12 at tail
    omega

end Erdos13OddColumns
end
section
namespace Erdos13OddColumns
open Finset FullColumns
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem ternary_strict_gap : ∃ W E : ℕ, 0<W ∧ ∀ (m : ℕ) (A : Finset ℕ), A⊆Icc 1 (4*m) →
    (∀x∈A,x%4≠2) → (∀j,0<j → j≤3 → Free j A) → W*A.card+m≤W*m+E := by
  classical
  obtain ⟨M,D,mp,four⟩:=strict_four
  let P:=3*M+1
  let W:=12*P*(2*P+1)
  let C:=40*P+3*D
  have pp : 0<P := by dsimp [P];omega
  refine ⟨W,(2*P+1)*C,by dsimp [W];positivity,?_⟩
  intro m A sub avoid strong
  let O:=A.filter (fun x=>x%2=1)
  let F:=A.filter (4∣·)
  have fsub : F⊆A:=filter_subset _ _
  have free:=strong 3 (by decide) (by decide)
  have hered {S : Finset ℕ} (inc : S⊆A) : Free 3 S := fun a ha b hb lt dv=>free a (inc ha) b (fun i=>inc (hb i)) lt dv
  have f:=four F (fsub.trans sub) (fun x hx=>(mem_filter.mp hx).2) (hered fsub)
  change 4*P*F.card≤M*(4*m)+D at f
  have cover : A⊆O∪F := by
    intro x hx
    by_cases h : x%2=1
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · have ax:=avoid x hx
      exact mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩)
  have ct:=(card_le_card cover).trans (card_union_le ..)
  have small (h : 6*O.card≤4*m+20) : 12*P*A.card+4*m≤12*P*m+C := by
    have pm : P*m=3*M*m+m := by dsimp [P];ring
    dsimp only [C]
    nlinarith only [Nat.mul_le_mul_left (12*P) ct,Nat.mul_le_mul_left (2*P) h,f,pm]
  rcases O.eq_empty_or_nonempty with empty|non
  · have z:=small (by simp [empty])
    have pay:=Nat.mul_le_mul_left (2*P+1) z
    dsimp only [W]
    nlinarith only [pay,Nat.zero_le (P*m),Nat.zero_le m]
  · let a:=O.min' non
    have am : a∈O:=O.min'_mem non
    obtain ⟨ha,ao⟩:=mem_filter.mp am
    have least (x : ℕ) (hx : x∈A) (odd : x%2=1) : a≤x:=O.min'_le _ (mem_filter.mpr ⟨hx,odd⟩)
    let H:=A.filter (a<·)
    let L:=F.filter (·≤a)
    have ls : L⊆F:=filter_subset _ _
    have lo:=four L (fun x hx=>mem_Icc.mpr ⟨(mem_Icc.mp (sub (fsub (ls hx)))).1,(mem_filter.mp hx).2⟩)
      (fun x hx=>(mem_filter.mp (ls hx)).2) (hered (ls.trans fsub))
    change 4*P*L.card≤M*a+D at lo
    have all : A⊆insert a (H∪L) := by
      intro x hx
      rcases lt_trichotomy x a with before|eq|after
      · apply mem_insert_of_mem
        apply mem_union_right
        have nd : x%2≠1 := fun odd=>before.not_ge (least x hx odd)
        have ex:=avoid x hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by omega⟩,before.le⟩
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx,after⟩))
    have cc:=card_le_card all
    have c1:=card_insert_le a (H∪L)
    have c2:=card_union_le H L
    have c3 : A.card≤H.card+L.card+1 := by omega
    have axes:=odd_axes A sub ha ao least avoid strong
    change 6*O.card≤4*m+a+7 ∧ (6*O.card≤4*m+20 ∨ 12*H.card+a≤12*m+15) at axes
    have gain : 12*P*A.card+a≤12*P*m+C := by
      rcases axes.2 with tiny|rich
      · have z:=small tiny
        have ua:=(mem_Icc.mp (sub ha)).2
        omega
      · have pa : P*a=3*M*a+a := by dsimp [P];ring
        dsimp only [C]
        nlinarith only [Nat.mul_le_mul_left P rich,Nat.mul_le_mul_left (12*P) c3,lo,pa,Nat.zero_le P]
    have loss : 12*P*A.card+4*m≤12*P*m+2*P*a+C := by
      have pm : P*m=3*M*m+m := by dsimp [P];ring
      dsimp only [C]
      nlinarith only [Nat.mul_le_mul_left (2*P) axes.1,Nat.mul_le_mul_left (12*P) ct,f,pm,Nat.zero_le P]
    dsimp only [W]
    nlinarith only [Nat.mul_le_mul_left (2*P) gain,loss,Nat.zero_le m]

end Erdos13OddColumns
end
section
namespace Erdos13OddColumns
open Finset FullColumns Erdos13OddCores
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem ternary_one_mass : ∃ V C : ℕ, 0<V ∧ ∀ (m : ℕ) (A : Finset ℕ),
    A⊆Icc 1 (4*m) → Free 3 A → m≤A.card → m≤V*(levelOne A).card+C := by
  classical
  obtain ⟨W,E,wp,gap⟩:=ternary_strict_gap
  obtain ⟨D,remove⟩:=Erdos13Shorter.simultaneous_removal 3 (8*W) (by omega)
  refine ⟨2*W,2*E+D,by omega,?_⟩
  intro m A sub free size
  obtain ⟨B,inc,loss,strong⟩:=remove (4*m) A sub free
  let Z:=A\B
  let L:=B.filter (fun x=>x%4≠2)
  have lb : L⊆B:=filter_subset _ _
  have cap:=gap m L (lb.trans (inc.trans sub)) (fun x hx=>(mem_filter.mp hx).2)
    (fun j jp jr a ha b hb=>strong j jp jr a (lb ha) b (fun i=>lb (hb i)))
  have cover : A⊆(L∪levelOne A)∪Z := by
    intro x hx
    by_cases xb : x∈B
    · apply mem_union_left
      by_cases two : x%4=2
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,two⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨xb,two⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,xb⟩)
  have ct:=(card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  change 8*W*Z.card≤4*m+D at loss
  nlinarith only [cap,loss,Nat.mul_le_mul_left W (size.trans ct),Nat.zero_le D]

end Erdos13OddColumns
end

namespace ResidueScreen
open Finset FullColumns

-- A residue class occupies at most one place per period, with a second bound on its final partial period.
private lemma bounded_class {d c lo hi : ℕ} (hd : 0<d) (S : Finset ℕ)
    (sub : S ⊆ Ioc lo hi) (cong : ∀x ∈ S,x%d=c) : d*S.card ≤ (hi-lo)+d := by
  classical
  -- Counting the progression from its first term avoids endpoint rounding at both ends.
  rcases S.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  let a:=S.min' ne
  have am : a ∈ S:=min'_mem .. 
  have amin (x) (hx:x ∈ S) : a ≤ x:=S.min'_le _ hx
  let f (x : ℕ) := (x-a)/d
  have rep (x) (hx:x ∈ S) : a+d*f x=x := by
    have eq : x ≡ a [MOD d] := (cong x hx).trans (cong a am).symm
    have dv := (Nat.modEq_iff_dvd' (amin x hx)).mp eq.symm
    dsimp [f]
    rw [Nat.mul_div_cancel' dv]
    exact Nat.add_sub_of_le (amin x hx)
  have fmaps (x) (hx:x ∈ S) : f x ∈ range ((hi-a)/d+1) := by
    apply mem_range.mpr
    have bound : x-a ≤ hi-a:=Nat.sub_le_sub_right (mem_Ioc.mp (sub hx)).2 _
    exact Nat.lt_succ_of_le (Nat.div_le_div_right bound)
  have bound:=card_le_card_of_injOn f fmaps (fun x hx y hy eq => by
    have u:=rep x hx
    have v:=rep y hy
    rw [eq] at u
    omega)
  rw [card_range] at bound
  have scaled:=Nat.mul_le_mul_left d bound
  have lim:=Nat.mul_div_le (hi-a) d
  have pos:=(mem_Ioc.mp (sub am)).1
  rw [Nat.mul_add,Nat.mul_one] at scaled
  omega

private lemma class_cap {p d c lo hi : ℕ} (dp:0<d) (S R : Finset ℕ)
    (sub : S ⊆ Ioc lo hi) (res : ∀x ∈ S,x%p ∈ R) (cg : ∀x ∈ S,x%d=c) (k : ℕ) :
    d*S.card ≤ d*(k*R.card)+(hi-(lo+k*p))+d := by
  let L:=S.filter (fun x=>x ≤ lo+k*p)
  let H:=S.filter (fun x=>¬x ≤ lo+k*p)
  have fit : L ⊆ Ico (lo+1) ((lo+1)+(k*p+0)) := by
    intro x hx
    have h:=mem_filter.mp hx
    exact mem_Ico.mpr ⟨(mem_Ioc.mp (sub h.1)).1,by omega⟩
  have low:=Erdos13HalfOccupied.count_by_period p k 0 (Nat.zero_le _) R _ L fit
    (fun x hx=>res x (mem_filter.mp hx).1)
  simp only [Nat.zero_min,Nat.add_zero] at low
  have high:=bounded_class dp H (show H ⊆ Ioc (lo+k*p) hi by
    intro x hx
    have h:=mem_filter.mp hx
    exact mem_Ioc.mpr ⟨by omega,(mem_Ioc.mp (sub h.1)).2⟩)
    (fun x hx=>cg x (mem_filter.mp hx).1)
  have split : L.card+H.card=S.card:=S.card_filter_add_card_filter_not _
  have dl:=Nat.mul_le_mul_left d low
  rw [←split,Nat.mul_add]
  omega

-- Multiplying by the period removes the floor on the number of complete rows.
private lemma coarse_cap {p lo hi : ℕ} (pp:0<p) (S R : Finset ℕ) (sub : S ⊆ Ioc lo hi)
    (res : ∀x ∈ S,x%p ∈ R) : p*S.card ≤ (hi-lo+p)*R.card := by
  let l:=hi-lo
  have eq : l/p*p+l%p=l := by simpa [Nat.mul_comm p,Nat.add_comm] using Nat.mod_add_div l p
  have fit : S ⊆ Ico (lo+1) ((lo+1)+(l/p*p+l%p)) := by
    intro x hx
    have h:=mem_Ioc.mp (sub hx)
    rw [eq]
    dsimp [l]
    exact mem_Ico.mpr ⟨h.1,by omega⟩
  have cap:=Erdos13HalfOccupied.count_by_period p (l/p) (l%p) (Nat.mod_lt _ pp).le R _ S fit res
  have rough : S.card ≤ (l/p+1)*R.card := by
    rw [Nat.add_mul,Nat.one_mul]
    exact cap.trans (Nat.add_le_add_left (min_le_right ..) _)
  have pfit : p*(l/p+1) ≤ l+p := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  calc p*S.card ≤ p*((l/p+1)*R.card) := Nat.mul_le_mul_left _ rough
       _ = (p*(l/p+1))*R.card := (Nat.mul_assoc ..).symm
       _ ≤ _ := Nat.mul_le_mul_right _ pfit

end ResidueScreen

namespace ResidueScreen
open Finset FullColumns
private lemma quarter_peak {r a N : ℕ} (hr : 3 ≤ r) (A H : Finset ℕ) (ha : a ∈ A)
    (ao : a%2=1) (loc : H ⊆ A.filter (a<·)) (fit : H ⊆ Ioc a N)
    (cong : ∀x ∈ H,x%4=a%4) (strong : ∀j,0<j → j ≤ r → Free j A) (an : a ≤ N) :
    (2*r+3)*H.card ≤ N+3 ∨ r*H.card ≤ a := by
  classical
  let P:=H.image (·/4)
  have inj : Set.InjOn (fun x : ℕ=>x/4) (↑H : Set ℕ) := by
    intro x hx y hy eq
    change x/4=y/4 at eq
    have q:=cong x hx
    have t:=cong y hy
    omega
  have cardP : P.card=H.card:=card_image_of_injOn inj
  let R:=P.image (·%a)
  have maps : Set.MapsTo (fun j : ℕ=>(4*j+a%4)%a) (R:Set ℕ) (((A.filter (a<·)).image (·%a)):Set ℕ) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hu
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
    have eq : 4*(x/4)+a%4=x := by have h:=cong x hx;omega
    have rep:=((Nat.mod_modEq (x/4) a).mul_left 4).add_right (a%4)
    rw [eq] at rep
    change (4*(x/4%a)+a%4)%a ∈ _
    rw [show (4*(x/4%a)+a%4)%a=x%a from rep]
    exact mem_image_of_mem _ (loc hx)
  have cop : Nat.Coprime 4 a := by
    have one:=Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ao)
    exact one.mul_left one
  have one : Set.InjOn (fun j : ℕ=>(4*j+a%4)%a) (R:Set ℕ) := by
    intro u hu v hv eq
    have same : 4*u+a%4≡4*v+a%4 [MOD a]:=eq
    have cancel:=Nat.ModEq.cancel_left_of_coprime cop.symm (same.add_right_cancel' (a%4))
    obtain ⟨x,_,rfl⟩:=mem_image.mp hu
    obtain ⟨y,_,rfl⟩:=mem_image.mp hv
    simpa only [Nat.ModEq,Nat.mod_mod] using cancel
  have bound:=OMA.Erdos13StrongResidues.tail_bound (show 0<r by omega) (show 0<a by omega) ha strong
  have lim:=Nat.mul_le_mul_left r (card_le_card_of_injOn _ maps one)
  have rc : r*R.card ≤ a := by omega
  let L:=N/4-a/4
  let k:=L/a
  let s:=L%a
  have div : k*a+s=L:=by simpa [k,s,Nat.mul_comm a,Nat.add_comm] using Nat.mod_add_div L a
  have win : P ⊆ Ico (a/4+1) (a/4+1+(k*a+s)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    have b:=mem_Ioc.mp (fit hx)
    have co:=cong x hx
    rw [div]
    dsimp [L]
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have ct:=Erdos13HalfOccupied.count_by_period a k s (Nat.mod_lt _ (show 0<a by omega)).le R _ P win
    (fun x hx=>mem_image_of_mem _ hx)
  rw [cardP] at ct
  have endpt : 4*L+a ≤ N+3 := by dsimp [L];omega
  let u:=min s R.card
  have uq : u ≤ R.card := min_le_right .. 
  have us : u ≤ s := min_le_left ..
  by_cases kz : k=0
  · right
    rw [kz,Nat.zero_mul,Nat.zero_add] at ct
    exact (Nat.mul_le_mul_left r (ct.trans uq)).trans rc
  · left
    have three : 3*R.card ≤ a:=(Nat.mul_le_mul_right _ (show 3 ≤ r by omega)).trans rc
    have ka : a ≤ k*a:=Nat.le_mul_of_pos_left a (Nat.pos_of_ne_zero kz)
    have cost : (2*r+3)*(k*R.card+u) ≤ 4*(k*a+s)+a := by
      nlinarith only [Nat.mul_le_mul_left k rc,Nat.mul_le_mul_left k three,Nat.mul_le_mul_left r uq,rc,us,ka]
    change H.card ≤ k*R.card+u at ct
    calc (2*r+3)*H.card ≤ (2*r+3)*(k*R.card+u) := Nat.mul_le_mul_left _ ct
         _ ≤ 4*(k*a+s)+a := cost
         _ ≤ N+3 := div ▸ endpt
end ResidueScreen

namespace TernaryScreen
open Finset
private lemma reflected_residues {p q d c w : ℕ} (qp:0<q) (dp:0<d) (cq:c<d)
    (pd:p∣q) (dd:d∣q) (phase:c+c+w≡0 [MOD d])
    (H:Finset ℕ) (cong:∀x ∈ H,x%d=c) (avoid:∀x ∈ H,∀y ∈ H,¬p∣x+y+w) :
    2*d*(H.image (·%q)).card ≤ q := by
  classical
  let R:=H.image (·%q)
  let P:=(range q).filter (fun n=>n%d=c)
  let f (t:ℕ):=(q-(t+w)%q)%q
  have res (t) (ht:t ∈ R) : t<q ∧ t%d=c := by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp ht
    exact ⟨Nat.mod_lt _ qp,(Nat.mod_mod_of_dvd _ dd).trans (cong _ hx)⟩
  have zero (t:ℕ) : f t+(t+w)≡0 [MOD q] := by
    have hi:=Nat.mod_lt (t+w) qp
    calc f t+(t+w) ≡ (q-(t+w)%q)+(t+w)%q [MOD q] :=
           (Nat.mod_modEq _ _).add (Nat.mod_modEq (t+w) q).symm
         _ ≡ 0 [MOD q] := by rw [Nat.sub_add_cancel hi.le];simp [Nat.ModEq]
  have inj : Set.InjOn f (R:Set ℕ) := by
    intro x hx y hy eq
    have g := (zero x).trans (zero y).symm
    rw [eq] at g
    exact (g.add_left_cancel' (f y) |>.add_right_cancel' w).eq_of_lt_of_lt (res x hx).1 (res y hy).1
  have sub:R ⊆ P:=fun x hx=>mem_filter.mpr ⟨mem_range.mpr (res _ hx).1,(res _ hx).2⟩
  have img:R.image f ⊆ P := by
    intro z zz
    obtain ⟨t,ht,rfl⟩:=mem_image.mp zz
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ qp),?_⟩
    have te:t≡c [MOD d]:=by simpa only [Nat.ModEq,Nat.mod_eq_of_lt cq] using (res t ht).2
    have rhs:c+(t+w)≡0 [MOD d]:=by
      have z:=(te.add_right w).add_left c
      exact z.trans (by simpa only [Nat.add_assoc] using phase)
    have ee:=((zero t).of_dvd dd).trans rhs.symm
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt cq] using ee.add_right_cancel' (t+w)
  have dis:Disjoint R (R.image f) := by
    apply disjoint_left.mpr
    intro z zr zi
    obtain ⟨t,tr,eq⟩:=mem_image.mp zi
    obtain ⟨x,hx,xz⟩:=mem_image.mp zr
    obtain ⟨y,hy,yt⟩:=mem_image.mp tr
    have xeq : x≡z [MOD q]:=by rw [←xz];exact (Nat.mod_modEq _ _).symm
    have yeq : y≡t [MOD q]:=by rw [←yt];exact (Nat.mod_modEq _ _).symm
    have hit : x+y+w≡0 [MOD q] := by
      rw [Nat.add_assoc]
      have zt:=xeq.add (yeq.add_right w)
      rw [←eq] at zt
      exact zt.trans (zero t)
    exact avoid x hx y hy (pd.trans (Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hit)))
  have pc:P.card ≤ q/d := by
    have maps (x) (hx:x ∈ P): x/d ∈ range (q/d) := by
      have b:=mem_range.mp (mem_filter.mp hx).1
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul dp).mpr
      rwa [Nat.div_mul_cancel dd]
    have count:=card_le_card_of_injOn (fun x:ℕ=>x/d) maps (fun x hx y hy eq=>by
      have l:=(mem_filter.mp hx).2
      have r:=(mem_filter.mp hy).2
      change x/d=y/d at eq
      have a:=Nat.mod_add_div x d
      have b:=Nat.mod_add_div y d
      rw [l,eq] at a
      rw [r] at b
      omega)
    simpa only [card_range] using count
  have card:=card_le_card (union_subset sub img)
  rw [card_union_of_disjoint dis,card_image_of_injOn inj] at card
  have bound:=Nat.mul_le_mul_left d (card.trans pc)
  rw [Nat.mul_div_cancel' dd] at bound
  change 2*d*R.card ≤ q
  nlinarith only [bound]

private lemma half_period_saved {q d c lo hi : ℕ} (qp:0<q) (dp:0<d)
    (H:Finset ℕ) (fit:H ⊆ Ioc lo hi) (cong:∀x ∈ H,x%d=c)
    (cap:2*d*(H.image (·%q)).card ≤ q) :
    2*d*H.card ≤ hi-lo+d*(H.image (·%q)).card+d := by
  let R:=H.image (·%q)
  let L:=hi-lo
  let k:=L/q
  let s:=L%q
  have decomp:k*q+s=L:=by simpa [k,s,Nat.mul_comm q,Nat.add_comm] using Nat.mod_add_div L q
  have win:H ⊆ Ico (lo+1) ((lo+1)+(k*q+s)) := by
    intro x hx
    have h:=mem_Ioc.mp (fit hx)
    rw [decomp]
    dsimp [L]
    exact mem_Ico.mpr ⟨h.1,by omega⟩
  have e:=Erdos13HalfOccupied.count_by_period q k s (Nat.mod_lt _ qp).le R _ H win (fun x hx=>mem_image_of_mem _ hx)
  have h : H.card ≤ k*R.card+R.card:=e.trans (Nat.add_le_add_left (min_le_right ..) _)
  have w:=ResidueScreen.class_cap dp H R fit (fun x hx=>mem_image_of_mem _ hx) cong k
  have diff : hi-(lo+k*q)=s := by
    by_cases order : lo ≤ hi
    · dsimp [L] at decomp;omega
    · have l0:L=0:=by dsimp [L];omega
      have s0:s=0:=by simp [s,l0]
      omega
  rw [diff] at w
  change 2*d*R.card ≤ q at cap
  change 2*d*H.card ≤ L+d*R.card+d
  nlinarith only [Nat.mul_le_mul_left d h,w,Nat.mul_le_mul_left k cap,decomp]
end TernaryScreen

namespace TernaryScreen
open Finset

-- Disjoint pairs of offsets (t,3t) occupy at least two ninths of the initial interval.
private lemma mul_holes {a b : ℕ} (U : Finset ℕ) (apart : ∀t ∈ U,3*t∉U) :
    ∃ M : Finset ℕ, M ⊆ Icc 1 b \ U ∧ 2*(b/9) ≤ M.card ∧ 
    ∀v ∈ M, v ≤ b/3 ∨ v%3=0 := by
  classical
  let t (i:ℕ):=3*(i/2)+i%2+1
  let f (i:ℕ):=if t i ∈ U then 3*t i else t i
  let I:=range (2*(b/9))
  have tp (i) : 0<t i ∧ t i%3≠0:=by dsimp [t];omega
  have tb (i) (hi:i ∈ I):3*t i ≤ b:=by have h:=mem_range.mp hi;dsimp [t];omega
  have ti (i j:ℕ) (h:t i=t j):i=j:=by dsimp [t] at h;omega
  have inject : Set.InjOn f (I:Set ℕ) := by
    intro i hi j hj eq
    have pi:=tp i
    have pj:=tp j
    dsimp [f] at eq
    split_ifs at eq with l r
    · apply ti;omega
    · omega
    · omega
    · exact ti _ _ eq
  refine ⟨I.image f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have pos:=tp i
    have up:=tb i hi
    dsimp [f]
    split_ifs with h
    · exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,up⟩,apart _ h⟩
    · exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩
  · rw [card_image_of_injOn inject,card_range]
  · intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have bound:=tb i hi
    dsimp [f]
    split_ifs <;> omega

-- Reflection in a-b pairs opposite offsets. The lower endpoint distinguishes each pair.
private lemma reflected_holes {a b : ℕ} (U X : Finset ℕ)
    (triple : ∀x ∈ U,∀y ∈ U,x+y+b≠a)
    (ok : ∀x ∈ X,1 ≤ x ∧ 2*x<a-b ∧ a-b-x ≤ b) :
    ∃ Y : Finset ℕ, Y ⊆ Icc 1 b \ U ∧ X.card=Y.card ∧ 
      ∀y ∈ Y,∃x ∈ X, y=x ∨ y=a-b-x := by
  classical
  let f (x:ℕ):=if x ∈ U then a-b-x else x
  have inject:Set.InjOn f (X:Set ℕ):=by
    intro x hx z hz eq
    have xh:=ok x hx
    have zh:=ok z hz
    dsimp [f] at eq
    split_ifs at eq <;> omega
  refine ⟨X.image f,?_,(card_image_of_injOn inject).symm,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    have bounds:=ok _ hx
    dsimp [f]
    split_ifs with h
    · exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        fun h' =>triple x h _ h' (by omega)⟩
    · exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    exact ⟨x,hx,by dsimp [f];split_ifs <;> simp_all⟩

private lemma full_offsets_bound {a s : ℕ} (U : Finset ℕ) (ua:U ⊆ Icc 1 s) (sa:s<a)
    (cap:3*U.card ≤ a) (apart:∀t ∈ U,3*t∉U)
    (no3:∀x ∈ U,∀y ∈ U,∀z ∈ U,x+y+z≠a) :
    6000*U.card+a ≤ 1000*a+2000*s+100000 := by
  classical
  rcases U.eq_empty_or_nonempty with empty|ne
  · simp [empty];omega
  let b:=U.max' ne
  have bu:b ∈ U:=U.max'_mem ..
  have upper: b ≤ s:=(mem_Icc.mp (ua bu)).2
  have within:U ⊆ Icc 1 b:=fun x hx=>mem_Icc.mpr ⟨(mem_Icc.mp (ua hx)).1,U.le_max' _ hx⟩
  let D:=Icc 1 b \ U
  have total:D.card+U.card=b := by
    have all:=card_sdiff_add_card_eq_card within
    simpa [D,Nat.card_Icc] using all
  obtain ⟨M,mi,mc,side⟩:=mul_holes (a:=a) (b:=b) U apart
  have mD : M.card ≤ D.card:=card_le_card mi
  by_cases low : 3*b ≤ a
  · omega
  by_cases mid : 7*b ≤ 3*a
  · let lo:=max (a-2*b) (b/3+1)
    let hi:=(a-b-1)/2
    let k:=if (a-b)%3=1 then 2 else 1
    let I:=range ((hi-lo)/3-1)
    let f (i:ℕ):=3*(lo/3+1+i)+k
    have param : k=1 ∨ k=2:=by dsimp [k];split_ifs <;> simp
    have par (x:ℕ) (h:x%3=k) (hlo:x ≤ a-b) : x%3≠0 ∧ (a-b-x)%3≠0 := by
      dsimp [k] at h
      split_ifs at h <;> omega
    have fpos (i) (hx:i ∈ I):lo ≤ f i ∧ f i ≤ hi ∧ f i%3=k:=by
      have h:=mem_range.mp hx
      change i<(hi-lo)/3-1 at h
      dsimp [f];omega
    let X:=I.image f
    have xok (x) (hx:x ∈ X) : lo ≤ x ∧ x ≤ hi ∧ x%3=k:= by
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      exact fpos i hi
    have xc:X.card=(hi-lo)/3-1:=by
      rw [show X.card=I.card from card_image_of_injective _ (by intro x y h;dsimp [f] at h;omega),card_range]
    obtain ⟨Y,yi,yc,members⟩:=reflected_holes U X (fun x hx y hy=>no3 x hx y hy b bu) (by
      intro x hx
      have h:=xok x hx
      dsimp [lo,hi] at h
      omega)
    have dis:Disjoint M Y:=by
      apply disjoint_left.mpr
      intro y ym yy
      obtain ⟨x,hx,path⟩:=members y yy
      have bnd:=xok x hx
      have sided:=side y ym
      have pars:=par x bnd.2.2 (by dsimp [hi] at bnd;omega)
      dsimp [lo,hi] at bnd
      rcases path with eq|eq <;> omega
    have card:=card_le_card (union_subset mi yi)
    rw [card_union_of_disjoint dis] at card
    change M.card+Y.card ≤ D.card at card
    dsimp [lo,hi] at xc
    omega
  by_cases wide : 25*b ≤ 13*a
  · let lo:=max (a-2*b) 1
    let hi:=(a-b-1)/2
    let X:=Icc lo hi
    obtain ⟨Y,yi,yc,_⟩:=reflected_holes U X (fun x hx y hy=>no3 x hx y hy b bu) (by
      intro x hx
      have h:=mem_Icc.mp hx
      dsimp [lo,hi] at h
      omega)
    have count:=card_le_card yi
    change Y.card ≤ D.card at count
    change (Icc lo hi).card=Y.card at yc
    rw [Nat.card_Icc] at yc
    dsimp [lo,hi] at yc
    omega
  · omega
end TernaryScreen

namespace TernaryScreen
open Finset FullColumns Erdos13OddColumns

private lemma positive_rows {a N : ℕ} (A H:Finset ℕ) (ha:a ∈ A) (ao:a%2=1)
    (inc:H ⊆ A.filter (a<·)) (fit:H ⊆ Ioc a N) (odd:∀x ∈ H,x%2=1)
    (strong:∀j,0<j → j ≤ 3 → Free j A) (an:a ≤ N) :
    6000*H.card+a ≤ 1000*N+100000 ∨ 3*H.card ≤ a := by
  classical
  let L:=(N-a)/2
  let k:=L/a
  let s:=L%a
  let T:=offsets a H
  let I:=range (k+1)
  let row (t:ℕ):=I.filter (fun j=>(2*j+1)*a+2*t ∈ H)
  let U:=T.filter (fun t=>row t=I)
  have ap:0<a:=by omega
  have decomp:k*a+s=L:=by simpa [k,s,Nat.mul_comm a,Nat.add_comm] using Nat.mod_add_div L a
  have sa:s<a:=Nat.mod_lt _ ap
  have up:(2*k+1)*a+2*s ≤ N:=by
    have h:2*L+a ≤ N:=by dsimp [L];omega
    nlinarith only [h,decomp]
  have tail:N ≤ (2*k+1)*a+2*s+1:=by
    have h:N ≤ 2*L+a+1:=by dsimp [L];omega
    nlinarith only [h,decomp]
  have cap:=offset_capacity (by decide : 0<3) ao A H ha inc strong
  change 3*T.card+1 ≤ a at cap
  have allrow {t j:ℕ} (ht:t ∈ U) (hj:j ≤ k) : (2*j+1)*a+2*t ∈ H := by
    have full:row t=I:=(mem_filter.mp ht).2
    have hit:j ∈ row t:=full ▸ mem_range.mpr (Nat.lt_succ_of_le hj)
    exact (mem_filter.mp hit).2
  have map : (↑H:Set ℕ).MapsTo (offset a) T:=fun x hx=>mem_image_of_mem _ hx
  have sum:=card_eq_sum_card_fiberwise map
  have count (t:ℕ) : (H.filter (fun x=>offset a x=t)).card ≤ (row t).card := by
    let f (x:ℕ):=halfIndex a x/a
    have rep (x) (hx:x ∈ H) : (2*f x+1)*a+2*offset a x=x := by
      have eq:=coordinates ao (mem_Ioc.mp (fit hx)).1
      simpa [layer,f,odd x hx] using eq
    have cmd (x) (hx:x ∈ H):f x ≤ k:=by
      have eq : halfIndex a x=(x-a)/2:=by simp [halfIndex,odd x hx]
      have le:halfIndex a x ≤ L:=by
        rw [eq]
        dsimp [L]
        exact Nat.div_le_div_right (Nat.sub_le_sub_right (mem_Ioc.mp (fit hx)).2 a)
      exact Nat.div_le_div_right le
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨mem,eq⟩:=mem_filter.mp hx
      have e:=rep x mem
      rw [eq] at e
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (cmd x mem)),by rwa [e]⟩
    · intro x hx y hy eq
      have ex:=rep x (mem_filter.mp hx).1
      have ey:=rep y (mem_filter.mp hy).1
      rw [(mem_filter.mp hx).2,eq] at ex
      rw [(mem_filter.mp hy).2] at ey
      omega
  have rows : H.card ≤ k*T.card+U.card := by
    have row_bound (t) (ht:t ∈ T) : (row t).card ≤ k+(if t ∈ U then 1 else 0) := by
      have sub:row t ⊆ I:=filter_subset _ _
      have cardI:I.card=k+1:=card_range _
      by_cases h:t ∈ U
      · rw [if_pos h,(mem_filter.mp h).2,cardI]
      · rw [if_neg h,Nat.add_zero]
        by_contra! gt
        have full:row t=I:=eq_of_subset_of_card_le sub (by omega)
        exact h (mem_filter.mpr ⟨ht,full⟩)
    calc H.card = ∑ t ∈ T,(H.filter (fun x=>offset a x=t)).card := sum
         _ ≤ ∑ t ∈ T,(row t).card := sum_le_sum (fun t _=>count t)
         _ ≤ ∑ t ∈ T,(k+(if t ∈ U then 1 else 0)) := sum_le_sum row_bound
         _ = k*T.card+U.card := by
           have filt:T.filter (fun t=>t ∈ U)=U:=by
             ext t
             simp only [mem_filter]
             exact and_iff_right_of_imp (fun h=> (filter_subset _ _ : U ⊆ T) h)
           simp [sum_add_distrib,Nat.mul_comm]
           exact congrArg Finset.card (Finset.inter_eq_right.mpr (filter_subset _ _ : U ⊆ T))
  have subU:U ⊆ T:=filter_subset _ _
  have ct:U.card ≤ T.card:=card_le_card subU
  by_cases kz:k=0
  · right
    rw [kz,Nat.zero_mul,Nat.zero_add] at rows
    omega
  · left
    have ua:U ⊆ Icc 1 s:=by
      intro t ht
      have last:=allrow ht (show k ≤ k from le_rfl)
      have b:=(mem_Ioc.mp (fit last)).2
      have pos:=nonzero_offsets ao A H ha inc (strong 1 (by decide) (by decide)) t (subU ht)
      exact mem_Icc.mpr ⟨pos,by omega⟩
    have apart (t) (ht:t ∈ U) : 3*t∉U := by
      intro tr
      have first:=allrow ht (Nat.zero_le k)
      have next:=allrow tr (show 1 ≤ k from Nat.pos_of_ne_zero kz)
      have x:a+2*t ∈ H := by simpa using first
      have y:3*(a+2*t) ∈ H := by convert next using 1 <;> ring
      have xi:=(mem_filter.mp (inc x)).1
      have yi:=(mem_filter.mp (inc y)).1
      apply strong 1 (by decide) (by decide) _ xi (fun _=>3*(a+2*t))
        (fun _=>yi) (fun _=>by omega)
      simpa using (dvd_mul_left (a+2*t) 3)
    have comb:=full_offsets_bound U ua sa (by omega) apart
      (fun x hx y hy z hz => triple_apart ao A H ha inc (strong 3 (by decide) (by decide)) (subU hx) (subU hy) (subU hz))
    have sc:=Nat.mul_le_mul_left k (show 3*T.card ≤ a by omega)
    nlinarith only [rows,comb,sc,up]
end TernaryScreen

namespace TernaryScreen
open Finset
private def rankAt (B:Finset ℕ) (x:ℕ):ℕ:=(B.filter (· ≤ x)).card

private lemma rank_select (B:Finset ℕ) (i:ℕ) (ip:0 < i) (cut:ℕ) (hi:i ≤ rankAt B cut) :
    ∃ x ∈ B, x ≤ cut ∧ rankAt B x=i := by
  induction cut with
  | zero =>
    by_cases b:0 ∈ B
    · have eq:B.filter (· ≤ 0)={0}:=by ext x;by_cases h:x=0 <;> simp [h,b]
      have one:rankAt B 0=1:=by simp only [rankAt,eq,card_singleton]
      exact ⟨0,b,le_rfl,by omega⟩
    · have empty:B.filter (· ≤ 0)=∅:=by ext x;by_cases h:x=0 <;> simp [h,b]
      simp only [rankAt,empty,card_empty] at hi
      omega
  | succ n ih =>
    by_cases old : i ≤ rankAt B n
    · obtain ⟨x,b,le,eq⟩:=ih old
      exact ⟨x,b,by omega,eq⟩
    by_cases b:n+1 ∈ B
    · have eq:B.filter (· ≤ n+1)=insert (n+1) (B.filter (· ≤ n)) := by
        ext x
        simp only [mem_filter,mem_insert]
        constructor
        · rintro ⟨mem,l⟩
          by_cases s:x=n+1
          · exact Or.inl s
          · exact Or.inr ⟨mem,by omega⟩
        · rintro (rfl|⟨mem,l⟩)
          · exact ⟨b,le_rfl⟩
          · exact ⟨mem,by omega⟩
      have nv:n+1∉B.filter (· ≤ n):=by simp
      have jump:rankAt B (n+1)=rankAt B n+1:=by simp [rankAt,eq,nv]
      exact ⟨_,b,le_rfl,by omega⟩
    · have eq:B.filter (· ≤ n+1)=B.filter (· ≤ n):=by
        ext x;simp only [mem_filter]
        constructor
        · rintro ⟨mem,l⟩
          have ne:x≠n+1:=fun e=>b (e ▸ mem)
          exact ⟨mem,by omega⟩
        · rintro ⟨mem,l⟩;exact ⟨mem,by omega⟩
      exact False.elim (old (by simpa [rankAt,eq] using hi))

private lemma spacing (B:Finset ℕ) (x y:ℕ) : rankAt B y ≤ rankAt B x+(y-x) := by
  have sub:B.filter (· ≤ y) ⊆ B.filter (· ≤ x)∪Ioc x y:=by
    intro t ht
    obtain ⟨mem,le⟩:=mem_filter.mp ht
    by_cases small:t ≤ x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,small⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,le⟩)
  have b:=(card_le_card sub).trans (card_union_le _ _)
  simpa only [rankAt,Nat.card_Ioc] using b

-- An integer multiple close to 8m labels each pivot. Two well-separated ranks cannot have the same label.
private lemma label_bound (R m cut e:ℕ) (B:Finset ℕ)
    (labels:∀ x ∈ B,x ≤ cut → ∃ k ≤ R, k*x ≤ 8*m+8*rankAt B x+e ∧ 8*m ≤ k*x+8*rankAt B x+e) :
    let Z:=32^(R+2)*(e+1)
    rankAt B cut ≤ Z ∨ m ≤ cut+2*Z := by
  intro Z
  by_contra! bad
  let v (i:Fin (R+2)):=32^(i.val+1)*(e+1)
  have vp (i) : e<v i:=by
    have h:1 ≤ (32:ℕ)^(i.val+1):=Nat.one_le_pow _ _ (by decide)
    dsimp [v]
    nlinarith only [Nat.mul_le_mul_right (e+1) h]
  have vl (i) : v i ≤ Z:=by
    dsimp [v,Z]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    have := i.isLt
    omega
  have ex (i:Fin (R+2)) : ∃x ∈ B,x ≤ cut ∧ rankAt B x=v i:=
    rank_select B (v i) (Nat.zero_lt_of_lt (vp i)) cut ((vl i).trans bad.1.le)
  choose x xmem xcut rank using ex
  choose k kl upper lower using fun i=>labels (x i) (xmem i) (xcut i)
  let color (i:Fin (R+2)):Fin (R+1):=⟨k i,by have := kl i;omega⟩
  have coll:=Fintype.exists_ne_map_eq_of_card_lt (f:=color) (by simp)
  obtain ⟨i,j,ne,same⟩:=coll
  have cmp (i j:Fin (R+2)) (lt:i<j) (eq:color i=color j) : False:=by
    have equal : k i=k j:=congrArg Fin.val eq
    have h0:32*v i ≤ v j:=by
      have ij:i.val+1+1 ≤ j.val+1:=by exact Nat.succ_le_succ lt
      have grow:=Nat.pow_le_pow_right (by decide : 1 ≤ 32) ij
      rw [pow_succ] at grow
      dsimp [v]
      nlinarith only [Nat.mul_le_mul_right (e+1) grow]
    have ui:=upper i
    have lj:=lower j
    have li:=lower i
    have uj:=upper j
    rw [rank i] at ui li
    rw [rank j] at uj lj
    have ki:9 ≤ k i:=by
      by_contra! small
      have b:=Nat.mul_le_mul_right (x i) (show k i ≤ 8 by omega)
      have l:=vl i
      have el:=vp i
      have c:=xcut i
      omega
    have gaps:=spacing B (x i) (x j)
    rw [rank i,rank j] at gaps
    have vi:=vp i
    have ordered:x i ≤ x j:=by omega
    have ds:=Nat.sub_add_cancel ordered
    have distance:=Nat.mul_le_mul_right (x j-x i) ki
    rw [←equal] at uj
    nlinarith only [ui,li,uj,distance,gaps,h0,vi,congrArg (k i*·) ds,Nat.zero_le e]
  rcases lt_or_gt_of_ne ne with l|l
  · exact cmp i j l same
  · exact cmp j i l same.symm
end TernaryScreen

namespace TernaryScreen
open Finset FullColumns
private abbrev strong3 (B:Finset ℕ):Prop:=∀ j:ℕ,0<j → j ≤ 3 → Free j B

private lemma odd_split {m : ℕ} (B:Finset ℕ) (sub:B ⊆ Icc 1 (4*m))
    (ne:(B.filter (fun x=>x%2=1)).Nonempty) :
    ∃ a ∈ B, a%2=1 ∧ a ≤ 4*m ∧ (∀x ∈ B,x%2=1 → a ≤ x) ∧ ∃H:Finset ℕ,
    H.card+1=(B.filter (fun x=>x%2=1)).card ∧ H ⊆ B.filter (a<·) ∧ H ⊆ Ioc a (4*m) ∧ 
    ∀x ∈ H,x%2=1 := by
  let O:=B.filter (fun x=>x%2=1)
  let a:=O.min' ne
  have am:a ∈ O:=O.min'_mem ..
  have ab: a ∈ B:=(mem_filter.mp am).1
  have least (x) (hx:x ∈ B) (o:x%2=1):a ≤ x:=O.min'_le _ (mem_filter.mpr ⟨hx,o⟩)
  let H:=O.erase a
  have hm (x) (hx:x ∈ H) : x ∈ B ∧ a<x ∧ x%2=1 := by
    obtain ⟨neq,xm⟩:=mem_erase.mp hx
    exact ⟨(mem_filter.mp xm).1,lt_of_le_of_ne (O.min'_le _ xm) neq.symm,(mem_filter.mp xm).2⟩
  exact ⟨a,ab,(mem_filter.mp am).2,(mem_Icc.mp (sub ab)).2,least,H,card_erase_add_one am,
    fun x hx=>mem_filter.mpr ⟨(hm x hx).1,(hm x hx).2.1⟩,
    fun x hx=>mem_Ioc.mpr ⟨(hm x hx).2.1,(mem_Icc.mp (sub (hm x hx).1)).2⟩,
    fun x hx=>(hm x hx).2.2⟩

private lemma one_class {m c z p : ℕ} (B:Finset ℕ) (sub:B ⊆ Icc 1 (4*m))
    (strong:strong3 B) (mem:p ∈ B) (small:p ≤ m) (least:∀ x ∈ B,p ≤ x)
    (cong:∀x ∈ B,x%2=1 → x%4=c) (half:m ≤ 2*(B.filter (fun x=>x%2=1)).card+z) :
    m ≤ 11*(z+2)+9 ∨ (B.filter (fun x=>x%4=2)).card ≤ 1 := by
  classical
  rcases (B.filter (fun x=>x%2=1)).eq_empty_or_nonempty with empty|ne
  · left;rw [empty,card_empty] at half;omega
  obtain ⟨a,memA,ao,an,amin,H,card,inc,fit,odd⟩:=odd_split B sub ne
  have hb {x:ℕ} (hx:x ∈ H):x ∈ B:=(mem_filter.mp (inc hx)).1
  have same (x) (hx:x ∈ H):x%4=a%4:=(cong _ (hb hx) (odd _ hx)).trans (cong _ memA ao).symm
  have peak:=ResidueScreen.quarter_peak (by decide : 3 ≤ 3) B H memA ao inc fit same strong an
  rcases peak with low|high
  · left;omega
  by_cases early:a ≤ m
  · left;omega
  have pe:p%2=0:=by
    by_contra bad
    have h:=amin p mem (by omega)
    omega
  by_cases hit:∃y ∈ B,p<y ∧ y%4=2
  swap
  · right
    have subp:B.filter (fun x=>x%4=2) ⊆ {p}:=by
      intro x hx
      obtain ⟨b,eq⟩:=mem_filter.mp hx
      have old:=least x b
      exact mem_singleton.mpr (by by_contra n;exact hit ⟨x,b,by omega,eq⟩)
    simpa using card_le_card subp
  left
  obtain ⟨y,ym,py,rem⟩:=hit
  have pp:0<p:=(mem_Icc.mp (sub mem)).1
  have cap:=reflected_residues (p:=p) (q:=2*p) (d:=4) (c:=a%4) (w:=y)
    (by omega) (by decide) (Nat.mod_lt _ (by decide)) (dvd_mul_left p 2)
    (Nat.dvd_of_mod_eq_zero (by omega)) (by change (a%4+a%4+y)%4=0%4;omega) H same (by
      intro x hx t ht
      have px:= (mem_Ioc.mp (fit hx)).1
      have pt:= (mem_Ioc.mp (fit ht)).1
      have dis:=strong 3 (by decide) (by decide) p mem ![x,t,y]
        (by intro i;fin_cases i <;> simp [hb hx,hb ht,ym])
        (by intro i;fin_cases i <;> simp <;> omega)
      simpa [Fin.sum_univ_three,Nat.add_assoc] using dis)
  have last:=half_period_saved (q:=2*p) (d:=4) (by omega) (by decide) H fit same cap
  omega

private lemma odd_upper {m z C p:ℕ} (B:Finset ℕ) (sub:B ⊆ Icc 1 (4*m)) (strong:strong3 B)
    (mem:p ∈ B) (small:p ≤ m) (pivot:∀a ∈ B,m ≤ 47239601*a+401*z+C) :
    5668752120000*(B.filter (fun x=>x%2=1)).card+10*m ≤ 
      3779168080000*m+4010*z+10*C+100180000000000 := by
  classical
  rcases (B.filter (fun x=>x%2=1)).eq_empty_or_nonempty with empty|ne
  · rw [empty,card_empty];omega
  obtain ⟨a,memA,ao,an,amin,H,card,inc,fit,odd⟩:=odd_split B sub ne
  rcases positive_rows B H memA ao inc fit odd strong an with low|high
  · have bound:=pivot a memA
    omega
  by_cases early:a ≤ m
  · omega
  have pp:0<p:=(mem_Icc.mp (sub mem)).1
  have pe:p%2=0:=by
    by_contra h
    have b:=amin p mem (by omega)
    omega
  have cap:=reflected_residues (p:=p) (q:=p) (d:=2) (c:=1) (w:=0) pp (by decide) (by decide)
    (dvd_refl p) (Nat.dvd_of_mod_eq_zero pe) (by decide) H odd (by
      intro x hx y hy
      have px:=(mem_Ioc.mp (fit hx)).1
      have py:=(mem_Ioc.mp (fit hy)).1
      have xm:=(mem_filter.mp (inc hx)).1
      have ym:=(mem_filter.mp (inc hy)).1
      have d:=strong 2 (by decide) (by decide) p mem ![x,y]
        (by intro i;fin_cases i <;> simp [xm,ym]) (by intro i;fin_cases i <;> simp <;> omega)
      simpa [Fin.sum_univ_two] using d)
  have last:=half_period_saved (q:=p) (d:=2) pp (by decide) H fit odd cap
  omega
end TernaryScreen

namespace TernaryScreen
open Finset FullColumns Erdos13OddCores

private lemma pivot_label {m z x:ℕ} (B:Finset ℕ) (sub:B ⊆ Icc 1 (4*m)) (strong:strong3 B)
    (clear:∀x ∈ B,¬4∣x) (mem:x ∈ B) (size:m ≤ B.card+z) (mx:m ≤ 100000000*x) :
    ∃k ≤ 1600000002,k*x ≤ 8*m+8*rankAt B x+(8*z+8) ∧ 8*m ≤ k*x+8*rankAt B x+(8*z+8) := by
  let p:=core x
  let n:=4*m/p
  let r:=4*m%p
  obtain ⟨odd,forms⟩:=core_spec (clear x mem)
  change p%2=1 at odd
  change x=p ∨ x=2*p at forms
  have pp:0<p:=by omega
  have identity:r+n*p=4*m:=by simpa [r,n,Nat.mul_comm p] using Nat.mod_add_div (4*m) p
  have rp:r<p:=Nat.mod_lt _ pp
  have close:=folded_tail B sub mem (clear x mem) (strong 2 (by decide) (by decide))
    (strong 3 (by decide) (by decide))
  have tail:B.filter (fun t=>x<t ∧ ¬4∣t)=B.filter (fun t=>¬t ≤ x):=by
    ext t
    simp only [mem_filter,not_le]
    exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,clear t h.1⟩⟩
  change 4*(B.filter (fun t=>x<t ∧ ¬4∣t)).card+min r (p-r) ≤ 4*m+4 at close
  rw [tail] at close
  have sum:=B.card_filter_add_card_filter_not (· ≤ x)
  change rankAt B x+(B.filter (fun t=>¬t ≤ x)).card=B.card at sum
  have dist:min r (p-r) ≤ 4*rankAt B x+4*z+4:=by omega
  have np:n ≤ 800000000:=by
    apply Nat.le_of_mul_le_mul_right (show n*p ≤ 800000000*p from ?_) pp
    rcases forms with h|h <;> omega
  have rounded:∃j ≤ 800000001,j*p ≤ 4*m+4*rankAt B x+4*z+4 ∧ 
        4*m ≤ j*p+4*rankAt B x+4*z+4 := by
    by_cases first:r ≤ p-r
    · rw [min_eq_left first] at dist
      exact ⟨n,by omega,by omega,by omega⟩
    · rw [min_eq_right (by omega)] at dist
      refine ⟨n+1,by omega,?_,?_⟩ <;> rw [Nat.add_mul,one_mul] <;> omega
  obtain ⟨j,jb,jl,jh⟩:=rounded
  rcases forms with h|h
  · refine ⟨2*j,by omega,?_,?_⟩ <;> rw [show 2*j*x=2*(j*p) by rw [h,Nat.mul_assoc]] <;> omega
  · refine ⟨j,by omega,?_,?_⟩ <;> rw [show j*x=2*(j*p) by rw [h];ring] <;> omega
end TernaryScreen

namespace TernaryScreen
open Finset FullColumns
private abbrev Boundary (m w C:ℕ):Prop:=∀S:Finset ℕ,(∀x ∈ S,0<x ∧ m ≤ x ∧ x ≤ 4*m) →
    Free 3 S → 2*(Ioc (3*m) (4*m)∩S).card ≤ m → w*S.card+m ≤ w*m+C
private lemma sparse_down {m:ℕ} {A B:Finset ℕ} (h:B ⊆ A) (sp:2*(Ioc (3*m) (4*m)∩A).card ≤ m):
    2*(Ioc (3*m) (4*m)∩B).card ≤ m:=
  (Nat.mul_le_mul_left 2 (card_le_card (inter_subset_inter (Subset.rfl) h))).trans sp

private lemma zero_mass (R w C V:ℕ) (limit:1600000002 ≤ R) :
    ∃Q E:ℕ, ∀(m z:ℕ) (B:Finset ℕ),B ⊆ Icc 1 (4*m) → strong3 B → (∀x ∈ B,¬4∣x) →
    m ≤ B.card+z → (∀x ∈ B,m ≤ 47239601*x+401*z+V) → Boundary m w C →
    2*(Ioc (3*m) (4*m)∩B).card ≤ m → m ≤ Q*z+E := by
  classical
  let P:=32^(R+2)
  let h:=4*w+4
  refine ⟨1000+h*(8*P+1),1000*(V+1)+h*(9*P+C+2),?_⟩
  intro m z B sub strong clear size pivot bd sparse
  by_cases tiny:m ≤ 1000*(z+V+1)
  · nlinarith only [tiny,Nat.zero_le (h*(8*P+1)*z),Nat.zero_le (h*(9*P+C+2))]
  let g:=m/(2*w+2)
  let cut:=m-g
  let Z:=P*(8*z+9)
  have gc:g ≤ m:=Nat.div_le_self .. 
  have cg:cut+g=m:=Nat.sub_add_cancel gc
  have split:=label_bound R m cut (8*z+8) B (by
    intro x hx _
    have px:=pivot _ hx
    obtain ⟨k,kl,ku,kd⟩:=pivot_label B sub strong clear hx size (by omega)
    exact ⟨k,kl.trans limit,ku,kd⟩)
  change rankAt B cut ≤ Z ∨ m ≤ cut+2*Z at split
  have gSmall:(2*w+2)*g ≤ m:=Nat.mul_div_le .. 
  have strict:m<(g+1)*(2*w+2):=by
    have e:=Nat.mod_add_div m (2*w+2)
    have t:=Nat.mod_lt m (by omega : 0<2*w+2)
    change m%(2*w+2)+(2*w+2)*g=m at e
    nlinarith only [e,t]
  have final:m ≤ h*(Z+z+C+1):=by
    rcases split with rankSmall|short
    · let hi:=B.filter (fun x=>m ≤ x)
      have hs:hi ⊆ B:=filter_subset _ _
      have cap:=bd hi (by
        intro x hx
        have b:=mem_Icc.mp (sub (hs hx))
        exact ⟨b.1,(mem_filter.mp hx).2,b.2⟩)
        (fun a ha b hb=>strong 3 (by decide) (by decide) a (hs ha) b (fun i=>hs (hb i)))
        (sparse_down hs sparse)
      have count:=B.card_filter_add_card_filter_not (fun x=>m ≤ x)
      have lo:B.filter (fun x=>¬m ≤ x) ⊆ B.filter (· ≤ m):=by
        intro x hx
        have t:=mem_filter.mp hx
        exact mem_filter.mpr ⟨t.1,by omega⟩
      have upper:=card_le_card lo
      change (B.filter (fun x=>¬m ≤ x)).card ≤ rankAt B m at upper
      change hi.card+(B.filter (fun x=>¬m ≤ x)).card=B.card at count
      have lower:=spacing B cut m
      have gap:m-cut=g:=(congrArg (fun v:ℕ=>v-cut) cg).symm.trans (Nat.add_sub_cancel_left cut g)
      rw [gap] at lower
      have mass:m ≤ hi.card+Z+g+z:=by omega
      dsimp only [h]
      nlinarith only [Nat.mul_le_mul_left w mass,cap,gSmall,Nat.zero_le Z,Nat.zero_le z,
        Nat.zero_le (w*Z),Nat.zero_le (w*z),Nat.zero_le (w*C),Nat.zero_le C,Nat.zero_le w,Nat.zero_le g]
    · have bound:g ≤ 2*Z:=by omega
      have s:=Nat.mul_le_mul_right (2*w+2) (Nat.add_le_add_right bound 1)
      dsimp only [h]
      nlinarith only [s,strict,Nat.zero_le (w*z),Nat.zero_le (w*C),Nat.zero_le z,Nat.zero_le C,Nat.zero_le w]
  dsimp only [Z] at final
  nlinarith only [final,Nat.zero_le z,Nat.zero_le V,Nat.zero_le h]
end TernaryScreen

namespace TernaryScreen
open Finset FullColumns
private lemma strong_sub {A B:Finset ℕ} (sub:B ⊆ A) (strong:strong3 A):strong3 B :=
  fun j jp jr a ha b hb=>strong j jp jr a (sub ha) b (fun i=>sub (hb i))
private lemma filter_cost (A B:Finset ℕ) (P:ℕ→Prop) [DecidablePred P] :
    (A.filter P).card ≤ (B.filter P).card+(A\B).card := by
  have cover : A.filter P ⊆ B.filter P∪(A\B) := by
    intro x hx
    obtain ⟨ax,prop⟩:=mem_filter.mp hx
    by_cases b:x ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨b,prop⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ax,b⟩)
  exact (card_le_card cover).trans (card_union_le _ _)

private lemma omit_class (A S:Finset ℕ) (P:ℕ→Prop) [DecidablePred P] :
    ∃B ⊆ S,(∀x ∈ B,¬P x) ∧ (A\B).card ≤ (A.filter P).card+(A\S).card := by
  let B:=S.filter (fun x=>¬P x)
  refine ⟨B,filter_subset _ _,fun x hx=>(mem_filter.mp hx).2,?_⟩
  have cover:A\B ⊆ A.filter P∪(A\S):=by
    intro x hx
    obtain ⟨ax,bx⟩:=mem_sdiff.mp hx
    by_cases sx:x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨ax,by by_contra h;exact bx (mem_filter.mpr ⟨sx,h⟩)⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ax,sx⟩)
  exact (card_le_card cover).trans (card_union_le _ _)

private lemma boundary_or_min {m w C z:ℕ} (B:Finset ℕ) (sub:B ⊆ Icc 1 (4*m))
    (strong:strong3 B) (sp:2*(Ioc (3*m) (4*m)∩B).card ≤ m) (bd:Boundary m w C) (size:m ≤ B.card+z):
    m ≤ w*z+C ∨ ∃p ∈ B,p ≤ m ∧ ∀x ∈ B,p ≤ x := by
  by_cases low:∃p ∈ B,p ≤ m
  · obtain ⟨p,pm,ps⟩:=low
    exact Or.inr ⟨B.min' ⟨p,pm⟩,B.min'_mem ..,(B.min'_le _ pm).trans ps,fun _ h=>B.min'_le _ h⟩
  left
  have cap:=bd B (by
    intro x hx
    have a:=mem_Icc.mp (sub hx)
    exact ⟨a.1,by by_contra! l;exact low ⟨x,hx,l.le⟩,a.2⟩)
    (strong 3 (by decide) (by decide)) sp
  nlinarith only [cap,Nat.mul_le_mul_left w size]

private lemma odd_transfer {m c w C V T:ℕ} (A S:Finset ℕ) (inc:S ⊆ A) (sub:A ⊆ Icc 1 (4*m))
    (strong:strong3 S) (bd:Boundary m w C) (size:m ≤ A.card)
    (half:m ≤ 2*(A.filter (fun x=>x%2=1)).card+1) (two:m ≤ V*(A.filter (fun x=>x%4=2)).card+T)
    (sp:2*(Ioc (3*m) (4*m)∩A).card ≤ m):
    m ≤ (100+2*w+V)*((A.filter (fun x=>x%2=1 ∧ x%4≠c)).card+(A\S).card+1)+C+T := by
  let u:=(A.filter (fun x=>x%2=1 ∧ x%4≠c)).card+(A\S).card
  change m ≤ (100+2*w+V)*(u+1)+C+T
  obtain ⟨B,bs,clear,cost⟩:=omit_class A S (fun x=>x%2=1 ∧ x%4≠c)
  change (A\B).card ≤ u at cost
  have ba:=bs.trans inc
  have cnt:=card_sdiff_add_card_eq_card ba
  have odd:=filter_cost A B (fun x=>x%2=1)
  have bw:=sparse_down ba sp
  have bsz:m ≤ B.card+(2*u+1):=by omega
  rcases boundary_or_min B (ba.trans sub) (strong_sub bs strong) bw bd bsz with tiny|⟨p,hp,pm,least⟩
  · nlinarith only [tiny,Nat.zero_le (V*u),Nat.zero_le V,Nat.zero_le w,Nat.zero_le u,Nat.zero_le T]
  have cl:=one_class (c:=c) B (ba.trans sub) (strong_sub bs strong) hp pm least
    (fun x hx o=>by by_contra h;exact clear x hx ⟨o,h⟩) (show m ≤ 2*(B.filter (fun x=>x%2=1)).card+(2*u+1) by omega)
  rcases cl with tiny|one
  · nlinarith only [tiny,Nat.zero_le (w*u),Nat.zero_le (V*u),Nat.zero_le w,Nat.zero_le V,Nat.zero_le C,Nat.zero_le T,Nat.zero_le u]
  have bound:=filter_cost A B (fun x=>x%4=2)
  have base:(A.filter (fun x=>x%4=2)).card ≤ u+1:=by omega
  nlinarith only [two,Nat.mul_le_mul_left V base,Nat.zero_le (w*u),Nat.zero_le u,Nat.zero_le w,Nat.zero_le C]
end TernaryScreen

namespace TernaryScreen
open Finset FullColumns
set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem ternary_record : ∃ W D:ℕ, ∀(m c:ℕ) (A:Finset ℕ), A ⊆ Icc 1 (4*m) → Free 3 A →
    m ≤ A.card → 2*(Ioc (3*m) (4*m)∩A).card ≤ m → 4*(Ioc (3*m) (4*m)∩A).card ≤ 2*m →
    m ≤ 2*(A.filter (fun x=>x%2=1)).card+1 →
    m ≤ W*(A.filter (fun x=>x%2=1 ∧ x%4≠c)).card+D ∧ 
    m ≤ W*(A.filter (fun x=>x%4=2)).card+D ∧ m ≤ W*(A.filter (fun x=>x%4=0)).card+D ∧ 
    5668752120000*(A.filter (fun x=>x%2=1)).card+m ≤ 3779168080000*m+D := by
  classical
  obtain ⟨w,C,wp,boundary⟩:=OMA.Erdos13Universal.boundary_sparse_stability 3 (by decide)
  obtain ⟨V,T,vp,two⟩:=Erdos13OddColumns.ternary_one_mass
  obtain ⟨G,pivot⟩:=Erdos13SmallPeriod.strong_pivot
  obtain ⟨Q,E,zeros⟩:=zero_mass 1600000002 w C G le_rfl
  let F:=100+2*w+V
  let M:=F+Q+5668752125000
  let K:=8*M
  have kp:0<K:=by dsimp [K,M,F];omega
  obtain ⟨J,removal⟩:=Erdos13Shorter.simultaneous_removal 3 K kp
  let W:=2*M+V
  let D:=2*F+2*C+2*T+2*E+J+10*G+100180000000000+22675008480001*(2*C+J)
  refine ⟨W,D,?_⟩
  intro m c A sub free size sp _ half
  obtain ⟨S,inc,loss,sr⟩:=removal (4*m) A sub free
  let L:=(A\S).card
  have strong:strong3 S:=sr
  change (8*M)*L ≤ 4*m+J at loss
  have budget:2*M*L ≤ m+J:=by nlinarith only [loss,Nat.zero_le J]
  have charge (v:ℕ) (h:v ≤ M):2*v*L ≤ m+J:=by
    have h':=Nat.mul_le_mul_right L h
    nlinarith only [budget,h']
  have fm:F ≤ M:=by dsimp [M];omega
  have qm:Q ≤ M:=by dsimp [M];omega
  have wm:w ≤ M:=by dsimp [M,F];omega
  have bd:Boundary m w C:=boundary m
  have both:=two m A sub free size
  change m ≤ V*(A.filter (fun x=>x%4=2)).card+T at both
  have first:=odd_transfer (c:=c) A S inc sub strong bd size half both sp
  change m ≤ F*((A.filter (fun x=>x%2=1 ∧ x%4≠c)).card+L+1)+C+T at first
  have cover (v n t:ℕ) (vW:v ≤ W) (tD:t ≤ D) (h:m ≤ v*n+t):m ≤ W*n+D :=
    h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ vW) tD)
  constructor
  · apply cover (2*F) _ (2*F+2*C+2*T+J)
    · dsimp [W];omega
    · dsimp only [D];omega
    · nlinarith only [first,charge F fm]
  constructor
  · exact cover V _ T (by dsimp [W];omega) (by dsimp only [D];omega) both
  have piv {B:Finset ℕ} {z:ℕ} (ba:B ⊆ A) (s:strong3 B) (sz:m ≤ B.card+z) (x) (hx:x ∈ B):
      m ≤ 47239601*x+401*z+G:=by
    have pp:=pivot B (ba.trans sub) hx s
    omega
  constructor
  · obtain ⟨B,bs,clear,cost⟩:=omit_class A S (fun x=>x%4=0)
    let z:=(A.filter (fun x=>x%4=0)).card+L
    change (A\B).card ≤ z at cost
    have ba:=bs.trans inc
    have count:=card_sdiff_add_card_eq_card ba
    have sz:m ≤ B.card+z:=by omega
    have strongB:=strong_sub bs strong
    have b:=zeros m z B (ba.trans sub) strongB (fun x hx h=>clear x hx (Nat.mod_eq_zero_of_dvd h))
      sz (piv ba strongB sz) bd (sparse_down ba sp)
    apply cover (2*Q) _ (2*E+J)
    · dsimp [W];omega
    · dsimp only [D];omega
    · dsimp only [z] at b
      nlinarith only [b,charge Q qm]
  have total:=card_sdiff_add_card_eq_card inc
  change L+S.card=A.card at total
  have sz:m ≤ S.card+L:=by omega
  rcases boundary_or_min S (inc.trans sub) strong (sparse_down inc sp) bd sz with scarce|⟨p,pm,ps,_⟩
  · have sm:m ≤ 2*C+J:=by nlinarith only [scarce,charge w wm]
    have fit:=card_le_card sub
    simp only [Nat.card_Icc,Nat.add_one_sub_one] at fit
    have odd:=card_le_card (filter_subset (fun x=>x%2=1) A)
    have d:22675008480001*(2*C+J) ≤ D:=Nat.le_add_left ..
    omega
  · have e:=odd_upper S (inc.trans sub) strong pm ps (piv inc strong sz)
    have f:=filter_cost A S (fun x=>x%2=1)
    change (A.filter (fun x=>x%2=1)).card ≤ (S.filter (fun x=>x%2=1)).card+L at f
    have b:=charge 5668752124010 (by dsimp [M];omega)
    have d:10*G+100180000000000+J ≤ D:=by dsimp only [D];omega
    omega
end TernaryScreen

theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R2.H2 := TernaryScreen.ternary_record
