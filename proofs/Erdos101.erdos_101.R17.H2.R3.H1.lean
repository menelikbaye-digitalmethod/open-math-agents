import OMAReductions.R_Erdos101_erdos_101_R17_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R17.H2.R3.H1: a 4-coloring of S makes at least 3 / 32 of the given
-- four-element subsets rainbow (one point of each color). A pair (A, B) of subsets of S colors x by
-- (x in A, x in B). For a member e = {e 0, e 1, e 2, e 3} and a permutation s of Fin 4, the pairs
-- coloring e k with s k for every k are those with prescribed traces of A and B on these four
-- points, so there are 2 ^ (|S| - 4) * 2 ^ (|S| - 4) of them; different permutations give disjoint
-- sets of pairs, and each such pair makes e rainbow, so at least 24 * 4 ^ (|S| - 4) of the 4 ^ |S|
-- pairs make e rainbow. Averaging over all pairs gives one with at least 24 / 256 = 3 / 32 of the
-- members rainbow; its color classes are the four parts.

namespace OMAStepE101Rainbow

open Finset EuclideanGeometry

variable {α : Type*} [DecidableEq α]

/-- Subsets of `s` with a prescribed trace on `B ⊆ s`. -/
theorem card_trace (s B U : Finset α) (hB : B ⊆ s) (hU : U ⊆ B) :
    (s.powerset.filter (fun V => V ∩ B = U)).card = 2 ^ (s.card - B.card) := by
  have h : (s.powerset.filter (fun V => V ∩ B = U)).card = (s \ B).powerset.card := by
    refine Finset.card_nbij' (fun V => V \ B) (fun W => W ∪ U) ?_ ?_ ?_ ?_
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      exact Finset.sdiff_subset_sdiff hV.1 le_rfl
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq]
      refine ⟨Finset.union_subset (hW.trans Finset.sdiff_subset) (hU.trans hB), ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact absurd hxB (Finset.mem_sdiff.mp (hW hx)).2
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hU hx⟩
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      show V \ B ∪ U = V
      rw [← hV.2, Finset.sdiff_union_inter]
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      show (W ∪ U) \ B = W
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact hx
        · exact absurd (hU hx) hxB
      · intro hx
        exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hW hx)).2⟩
  rw [h, Finset.card_powerset, Finset.card_sdiff_of_subset hB]

/-- The color of `x` given by the pair `(A, B)`. -/
def color (A B : Finset α) (x : α) : Fin 4 :=
  if x ∈ A then (if x ∈ B then 3 else 2) else (if x ∈ B then 1 else 0)

theorem color_eq_iff (A B : Finset α) (x : α) (i : Fin 4) :
    color A B x = i ↔ ((x ∈ A ↔ (i = 2 ∨ i = 3)) ∧ (x ∈ B ↔ (i = 1 ∨ i = 3))) := by
  unfold color
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> fin_cases i <;> simp [hA, hB]

theorem mem_W_iff (W : Fin 4 → Finset α) (hW : Pairwise (fun i j => Disjoint (W i) (W j)))
    {x : α} {i : Fin 4} (hx : x ∈ W i) (j : Fin 4) : x ∈ W j ↔ i = j := by
  constructor
  · intro hj
    by_contra hne
    exact disjoint_left.mp (hW hne) hx hj
  · rintro rfl
    exact hx

theorem mem_X_iff (W : Fin 4 → Finset α) (x : α) :
    x ∈ W 0 ∪ W 1 ∪ W 2 ∪ W 3 ↔ ∃ i, x ∈ W i := by
  simp only [mem_union]
  constructor
  · rintro (((h | h) | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  · rintro ⟨i, h⟩
    fin_cases i <;> simp_all

theorem good_iff (G A B : Finset α) (W : Fin 4 → Finset α)
    (hW : Pairwise (fun i j => Disjoint (W i) (W j))) (hWG : ∀ i, W i ⊆ G) :
    (∀ i, W i ⊆ G.filter (fun x => color A B x = i)) ↔
      (A ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) = W 2 ∪ W 3 ∧ B ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) = W 1 ∪ W 3) := by
  constructor
  · intro h
    have hc : ∀ i, ∀ x ∈ W i, color A B x = i := fun i x hx => (mem_filter.mp (h i hx)).2
    constructor
    · ext x
      rw [mem_inter, mem_X_iff, mem_union]
      constructor
      · rintro ⟨hxA, j, hxj⟩
        rcases ((color_eq_iff A B x j).mp (hc j x hxj)).1.mp hxA with rfl | rfl
        · exact Or.inl hxj
        · exact Or.inr hxj
      · rintro (hx2 | hx3)
        · exact ⟨((color_eq_iff A B x 2).mp (hc 2 x hx2)).1.mpr (Or.inl rfl), 2, hx2⟩
        · exact ⟨((color_eq_iff A B x 3).mp (hc 3 x hx3)).1.mpr (Or.inr rfl), 3, hx3⟩
    · ext x
      rw [mem_inter, mem_X_iff, mem_union]
      constructor
      · rintro ⟨hxB, j, hxj⟩
        rcases ((color_eq_iff A B x j).mp (hc j x hxj)).2.mp hxB with rfl | rfl
        · exact Or.inl hxj
        · exact Or.inr hxj
      · rintro (hx1 | hx3)
        · exact ⟨((color_eq_iff A B x 1).mp (hc 1 x hx1)).2.mpr (Or.inl rfl), 1, hx1⟩
        · exact ⟨((color_eq_iff A B x 3).mp (hc 3 x hx3)).2.mpr (Or.inr rfl), 3, hx3⟩
  · rintro ⟨hA, hB⟩ i x hx
    have hxX : x ∈ W 0 ∪ W 1 ∪ W 2 ∪ W 3 := (mem_X_iff W x).mpr ⟨i, hx⟩
    refine mem_filter.mpr ⟨hWG i hx, (color_eq_iff A B x i).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · intro hxA
      have hmem : x ∈ W 2 ∪ W 3 := by
        rw [← hA]
        exact mem_inter.mpr ⟨hxA, hxX⟩
      rcases mem_union.mp hmem with h2 | h3
      · exact Or.inl ((mem_W_iff W hW hx 2).mp h2)
      · exact Or.inr ((mem_W_iff W hW hx 3).mp h3)
    · rintro (rfl | rfl)
      · have hmem : x ∈ A ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hA]
          exact mem_union_left _ hx
        exact (mem_inter.mp hmem).1
      · have hmem : x ∈ A ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hA]
          exact mem_union_right _ hx
        exact (mem_inter.mp hmem).1
    · intro hxB
      have hmem : x ∈ W 1 ∪ W 3 := by
        rw [← hB]
        exact mem_inter.mpr ⟨hxB, hxX⟩
      rcases mem_union.mp hmem with h1 | h3
      · exact Or.inl ((mem_W_iff W hW hx 1).mp h1)
      · exact Or.inr ((mem_W_iff W hW hx 3).mp h3)
    · rintro (rfl | rfl)
      · have hmem : x ∈ B ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hB]
          exact mem_union_left _ hx
        exact (mem_inter.mp hmem).1
      · have hmem : x ∈ B ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hB]
          exact mem_union_right _ hx
        exact (mem_inter.mp hmem).1

/-- The singleton classes given by an enumeration `e` of four points and a permutation `σ`. -/
def Wp (e : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : Finset α := {e (σ.symm i)}

/-- Each point of `T` gets its own color. -/
abbrev Rainbow (c : α → Fin 4) (T : Finset α) : Prop :=
  ∀ i, (T.filter (fun x => c x = i)).card = 1

theorem count_perm (S : Finset α) (e : Fin 4 → α) (he : Function.Injective e)
    (heS : ∀ k, e k ∈ S) (σ : Equiv.Perm (Fin 4)) :
    ((S.powerset ×ˢ S.powerset).filter (fun AB =>
      ∀ i, Wp e σ i ⊆ S.filter (fun x => color AB.1 AB.2 x = i))).card =
        2 ^ (S.card - 4) * 2 ^ (S.card - 4) := by
  have hW : Pairwise (fun i j => Disjoint (Wp e σ i) (Wp e σ j)) := by
    intro i j hij
    unfold Wp
    rw [disjoint_singleton]
    intro h
    exact hij (σ.symm.injective (he h))
  have hWG : ∀ i, Wp e σ i ⊆ S := fun i => singleton_subset_iff.mpr (heS _)
  have hX : Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3 = univ.image e := by
    ext x
    rw [mem_X_iff (Wp e σ), mem_image]
    constructor
    · rintro ⟨i, hi⟩
      unfold Wp at hi
      exact ⟨σ.symm i, mem_univ _, (mem_singleton.mp hi).symm⟩
    · rintro ⟨k, _, rfl⟩
      refine ⟨σ k, ?_⟩
      unfold Wp
      rw [Equiv.symm_apply_apply]
      exact mem_singleton_self _
  have hXS : Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3 ⊆ S :=
    union_subset (union_subset (union_subset (hWG 0) (hWG 1)) (hWG 2)) (hWG 3)
  have hX4 : (Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3).card = 4 := by
    rw [hX, card_image_of_injective _ he, card_univ, Fintype.card_fin]
  have hPA : Wp e σ 2 ∪ Wp e σ 3 ⊆ Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3 := by
    intro x hx
    rw [mem_X_iff (Wp e σ)]
    rcases mem_union.mp hx with h | h
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  have hPB : Wp e σ 1 ∪ Wp e σ 3 ⊆ Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3 := by
    intro x hx
    rw [mem_X_iff (Wp e σ)]
    rcases mem_union.mp hx with h | h
    · exact ⟨1, h⟩
    · exact ⟨3, h⟩
  have hfilt : (S.powerset ×ˢ S.powerset).filter (fun AB =>
      ∀ i, Wp e σ i ⊆ S.filter (fun x => color AB.1 AB.2 x = i)) =
      (S.powerset.filter (fun A => A ∩ (Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3) =
        Wp e σ 2 ∪ Wp e σ 3)) ×ˢ
      (S.powerset.filter (fun B => B ∩ (Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3) =
        Wp e σ 1 ∪ Wp e σ 3)) := by
    ext ⟨A, B⟩
    simp only [mem_filter, mem_product]
    rw [good_iff S A B (Wp e σ) hW hWG]
    tauto
  rw [hfilt, card_product, card_trace S _ _ hXS hPA, card_trace S _ _ hXS hPB, hX4]

theorem count_rainbow (S T : Finset α) (hTS : T ⊆ S) (hT4 : T.card = 4) :
    3 * (2 ^ S.card * 2 ^ S.card) ≤ 32 * ((S.powerset ×ˢ S.powerset).filter (fun AB =>
      Rainbow (color AB.1 AB.2) T)).card := by
  have hcT : Fintype.card T = 4 := by rw [Fintype.card_coe, hT4]
  obtain ⟨e, he, heT, hsurj⟩ : ∃ e : Fin 4 → α, Function.Injective e ∧ (∀ k, e k ∈ T) ∧
      ∀ x ∈ T, ∃ k, e k = x := by
    refine ⟨fun k => ((Fintype.equivFinOfCardEq hcT).symm k : α), ?_, ?_, ?_⟩
    · intro k l h
      exact (Fintype.equivFinOfCardEq hcT).symm.injective (Subtype.ext h)
    · intro k
      exact ((Fintype.equivFinOfCardEq hcT).symm k).2
    · intro x hx
      refine ⟨Fintype.equivFinOfCardEq hcT ⟨x, hx⟩, ?_⟩
      simp
  have heS : ∀ k, e k ∈ S := fun k => hTS (heT k)
  have hn : 4 ≤ S.card := hT4 ▸ card_le_card hTS
  have hsub : (univ : Finset (Equiv.Perm (Fin 4))).biUnion (fun σ =>
      (S.powerset ×ˢ S.powerset).filter (fun AB =>
        ∀ i, Wp e σ i ⊆ S.filter (fun x => color AB.1 AB.2 x = i))) ⊆
      (S.powerset ×ˢ S.powerset).filter (fun AB => Rainbow (color AB.1 AB.2) T) := by
    intro AB hAB
    obtain ⟨σ, _, hσ⟩ := mem_biUnion.mp hAB
    obtain ⟨hAB1, hgood⟩ := mem_filter.mp hσ
    have hc : ∀ k, color AB.1 AB.2 (e k) = σ k := by
      intro k
      have hmem : e k ∈ Wp e σ (σ k) := by
        unfold Wp
        rw [Equiv.symm_apply_apply]
        exact mem_singleton_self _
      exact (mem_filter.mp (hgood (σ k) hmem)).2
    refine mem_filter.mpr ⟨hAB1, fun i => card_eq_one.mpr ⟨e (σ.symm i), ?_⟩⟩
    ext x
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hxT, hxc⟩
      obtain ⟨k, rfl⟩ := hsurj x hxT
      rw [hc k] at hxc
      rw [← hxc, Equiv.symm_apply_apply]
    · rintro rfl
      exact ⟨heT _, by rw [hc, Equiv.apply_symm_apply]⟩
  have hdisj : ((univ : Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))).PairwiseDisjoint
      (fun σ => (S.powerset ×ˢ S.powerset).filter (fun AB =>
        ∀ i, Wp e σ i ⊆ S.filter (fun x => color AB.1 AB.2 x = i))) := by
    intro σ _ τ _ hστ
    show Disjoint _ _
    refine disjoint_left.mpr ?_
    intro AB h1 h2
    obtain ⟨_, hg1⟩ := mem_filter.mp h1
    obtain ⟨_, hg2⟩ := mem_filter.mp h2
    apply hστ
    ext k
    have hm1 : e k ∈ Wp e σ (σ k) := by
      unfold Wp
      rw [Equiv.symm_apply_apply]
      exact mem_singleton_self _
    have hm2 : e k ∈ Wp e τ (τ k) := by
      unfold Wp
      rw [Equiv.symm_apply_apply]
      exact mem_singleton_self _
    have e1 := (mem_filter.mp (hg1 (σ k) hm1)).2
    have e2 := (mem_filter.mp (hg2 (τ k) hm2)).2
    rw [← e1, ← e2]
  have hcard : ((univ : Finset (Equiv.Perm (Fin 4))).biUnion (fun σ =>
      (S.powerset ×ˢ S.powerset).filter (fun AB =>
        ∀ i, Wp e σ i ⊆ S.filter (fun x => color AB.1 AB.2 x = i)))).card =
      24 * (2 ^ (S.card - 4) * 2 ^ (S.card - 4)) := by
    rw [card_biUnion hdisj, sum_congr rfl (fun σ _ => count_perm S e he heS σ), sum_const,
      card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    rfl
  have hle := card_le_card hsub
  rw [hcard] at hle
  have h16 : 2 ^ S.card = 16 * 2 ^ (S.card - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
    congr 1
    omega
  rw [h16]
  nlinarith

theorem rainbow {ι : Type*} (S : Finset α) (J : Finset ι) (T : ι → Finset α)
    (hT : ∀ L ∈ J, T L ⊆ S ∧ (T L).card = 4) :
    ∃ c : α → Fin 4, 3 * J.card ≤ 32 * (J.filter (fun L => Rainbow c (T L))).card := by
  have hsum : ∑ AB ∈ S.powerset ×ˢ S.powerset, 3 * J.card ≤
      ∑ AB ∈ S.powerset ×ˢ S.powerset,
        32 * (J.filter (fun L => Rainbow (color AB.1 AB.2) (T L))).card := by
    rw [sum_const, card_product, card_powerset, smul_eq_mul, ← mul_sum]
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    calc 2 ^ S.card * 2 ^ S.card * (3 * J.card) = ∑ L ∈ J, 3 * (2 ^ S.card * 2 ^ S.card) := by
          rw [sum_const, smul_eq_mul]
          ring
      _ ≤ ∑ L ∈ J, 32 * ∑ AB ∈ S.powerset ×ˢ S.powerset,
            if Rainbow (color AB.1 AB.2) (T L) then 1 else 0 := by
          apply sum_le_sum
          intro L hL
          rw [← card_filter]
          exact count_rainbow S (T L) (hT L hL).1 (hT L hL).2
  obtain ⟨AB, _, hle⟩ := exists_le_of_sum_le
    ⟨(∅, ∅), mem_product.mpr ⟨empty_mem_powerset S, empty_mem_powerset S⟩⟩ hsum
  exact ⟨color AB.1 AB.2, hle⟩

theorem disj_classes (S : Finset α) (c : α → Fin 4) (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (S.filter (fun x => c x = i)) (S.filter (fun x => c x = j)) := by
  refine disjoint_left.mpr ?_
  intro x h1 h2
  exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

theorem inter_class (S e : Finset α) (he : e ⊆ S) (c : α → Fin 4) (i : Fin 4) :
    e ∩ S.filter (fun x => c x = i) = e.filter (fun x => c x = i) := by
  ext x
  simp only [mem_inter, mem_filter]
  constructor
  · rintro ⟨hxe, _, hxc⟩
    exact ⟨hxe, hxc⟩
  · rintro ⟨hxe, hxc⟩
    exact ⟨hxe, he hxe, hxc⟩

end OMAStepE101Rainbow

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R17_H2_R3.H1 := by
  intro S F hF
  have h4 : ∀ e ∈ F, e ⊆ S ∧ e.card = 4 := fun e he => Finset.mem_powersetCard.mp (hF he)
  obtain ⟨c, hc⟩ := OMAStepE101Rainbow.rainbow S F (fun e => e) h4
  refine ⟨S.filter (fun x => c x = 0), S.filter (fun x => c x = 1), S.filter (fun x => c x = 2),
    S.filter (fun x => c x = 3),
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _,
    OMAStepE101Rainbow.disj_classes S c 0 1 (by decide),
    OMAStepE101Rainbow.disj_classes S c 0 2 (by decide),
    OMAStepE101Rainbow.disj_classes S c 0 3 (by decide),
    OMAStepE101Rainbow.disj_classes S c 1 2 (by decide),
    OMAStepE101Rainbow.disj_classes S c 1 3 (by decide),
    OMAStepE101Rainbow.disj_classes S c 2 3 (by decide), ?_⟩
  refine hc.trans (Nat.mul_le_mul_left 32 (Finset.card_le_card ?_))
  intro e he
  obtain ⟨heF, hr⟩ := Finset.mem_filter.mp he
  have heS := (h4 e heF).1
  refine Finset.mem_filter.mpr ⟨heF, ?_, ?_, ?_, ?_⟩
  · rw [OMAStepE101Rainbow.inter_class S e heS c 0]
    exact hr 0
  · rw [OMAStepE101Rainbow.inter_class S e heS c 1]
    exact hr 1
  · rw [OMAStepE101Rainbow.inter_class S e heS c 2]
    exact hr 2
  · rw [OMAStepE101Rainbow.inter_class S e heS c 3]
    exact hr 3
