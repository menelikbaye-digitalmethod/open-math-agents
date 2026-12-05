import OMAReductions.R_Erdos101_erdos_101_R22_H2_R3

/-! Proof of Erdos101.erdos_101.R22.H2.R3.H1 via iterative minimum-degree peeling. -/

namespace OMA.P_Erdos101_erdos_101_R22_H2_R3_H1

open EuclideanGeometry
open scoped Classical

private lemma four_lines_finite_93247 (U : Finset ℝ²) :
    (linesWithPointsFor 4 (U : Set ℝ²)).Finite := by
  apply (U.finite_toSet.image2 (fun p q => line[ℝ, p, q]) U.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma pair_bound_ncard_93247 (U : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card * U.card := by
  have hfin := four_lines_finite_93247 U
  set B := hfin.toFinset
  have hBcard : B.card = (linesWithPointsFor 4 (U : Set ℝ²)).ncard :=
    (Set.ncard_eq_toFinset_card _ hfin).symm
  rw [← hBcard]
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (U.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    obtain ⟨⟨a1, _, b1, _, _, rfl⟩, _⟩ := hfin.mem_toFinset.mp hL1
    obtain ⟨⟨a2, _, b2, _, _, rfl⟩, _⟩ := hfin.mem_toFinset.mp hL2
    have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ B, (pairsOf L).card = 12 := by
    intro L hL
    have hL4 := (hfin.mem_toFinset.mp hL).2
    have h4 : (U.filter (fun p => p ∈ L)).card = 4 := by
      have he : ((U.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ U := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, he]
      exact hL4
    dsimp [pairsOf]
    rw [Finset.offDiag_card, h4]
  have hsub : B.biUnion pairsOf ⊆ U.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc 12 * B.card = ∑ L ∈ B, (pairsOf L).card := by
        rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.offDiag.card := Finset.card_le_card hsub
    _ = U.card * U.card - U.card := U.offDiag_card
    _ ≤ U.card * U.card := Nat.sub_le _ _

private lemma erase_lines_le_93247 (T : Finset ℝ²) (p : ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((T.erase p : Finset ℝ²) : Set ℝ²)).ncard +
        ({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}).ncard := by
  have hsub : linesWithPointsFor 4 (T : Set ℝ²) ⊆
      linesWithPointsFor 4 ((T.erase p : Finset ℝ²) : Set ℝ²) ∪
        {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L} := by
    intro L hL
    by_cases hpL : p ∈ L
    · exact Or.inr ⟨hL, hpL⟩
    · left
      obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
      refine ⟨⟨a, ?_, b, ?_, hab, rfl⟩, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun h => hpL (h ▸ left_mem_affineSpan_pair ℝ a b), Finset.mem_coe.mp ha⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun h => hpL (h ▸ right_mem_affineSpan_pair ℝ a b), Finset.mem_coe.mp hb⟩)
      · have heq : ((line[ℝ, a, b] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩
            ((T.erase p : Finset ℝ²) : Set ℝ²) =
            ((line[ℝ, a, b] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ (T : Set ℝ²) := by
          ext x
          simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
          constructor
          · rintro ⟨hxL, _, hxT⟩; exact ⟨hxL, hxT⟩
          · rintro ⟨hxL, hxT⟩; exact ⟨hxL, fun h => hpL (h ▸ hxL), hxT⟩
        rw [heq]
        exact hcard
  have hfin1 := four_lines_finite_93247 (T.erase p)
  have hfin2 := (four_lines_finite_93247 T).subset (fun L (h : L ∈ {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}) => h.1)
  exact (Set.ncard_le_ncard hsub (hfin1.union hfin2)).trans (Set.ncard_union_le _ _)

theorem h1_93247 :
    ∀ (S : Finset ℝ²) (ε : ℝ), 0 < ε → 0 < S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      ε * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
      ∃ T : Finset ℝ², T ⊆ S ∧ ε * S.card ≤ (T.card : ℝ) ∧
        ∀ p ∈ T, ε / 2 * S.card ≤
          (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}).ncard : ℝ) := by
  intro S ε hε hS _ hdense
  have hε_le : ε ≤ 1 / 12 := by
    have hpb : (12 : ℝ) * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have h := pair_bound_ncard_93247 S
      have hR : ((12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℕ) : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hR
      nlinarith
    have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
    nlinarith
  have peel : ∀ n : ℕ, ∀ T : Finset ℝ², T.card = n → T ⊆ S →
      ε * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) +
        ((S.card - T.card : ℕ) : ℝ) * (ε / 2 * (S.card : ℝ)) →
      ∃ T' : Finset ℝ², T' ⊆ T ∧ ε * (S.card : ℝ) ≤ (T'.card : ℝ) ∧
        ∀ p ∈ T', ε / 2 * (S.card : ℝ) ≤
          (({L ∈ linesWithPointsFor 4 (T' : Set ℝ²) | p ∈ L}).ncard : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTcard hTS hinv
      by_cases hdeg : ∀ p ∈ T, ε / 2 * (S.card : ℝ) ≤
          (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}).ncard : ℝ)
      · refine ⟨T, Finset.Subset.refl T, ?_, hdeg⟩
        have hsub_le : ((S.card - T.card : ℕ) : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Nat.sub_le S.card T.card
        have hLT : ε / 2 * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) := by
          have : ((S.card - T.card : ℕ) : ℝ) * (ε / 2 * (S.card : ℝ)) ≤
              (S.card : ℝ) * (ε / 2 * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hsub_le (by positivity)
          nlinarith
        have hpbT : (12 : ℝ) * ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤ (T.card : ℝ) ^ 2 := by
          have h := pair_bound_ncard_93247 T
          have hR : ((12 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℕ) : ℝ) ≤ ((T.card * T.card : ℕ) : ℝ) := by
            exact_mod_cast h
          push_cast at hR
          nlinarith
        have hsq : (ε * (S.card : ℝ)) ^ 2 ≤ (T.card : ℝ) ^ 2 := by nlinarith
        have hTnn : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
        have hεSnn : 0 ≤ ε * (S.card : ℝ) := by positivity
        nlinarith
      · push Not at hdeg
        obtain ⟨p, hpT, hplow⟩ := hdeg
        set T₁ := T.erase p
        have hT1_sub : T₁ ⊆ T := Finset.erase_subset p T
        have hT1_S : T₁ ⊆ S := hT1_sub.trans hTS
        have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨p, hpT⟩
        have hT_le_S : T.card ≤ S.card := Finset.card_le_card hTS
        have hT1_card : T₁.card = T.card - 1 := Finset.card_erase_of_mem hpT
        have hT1_lt : T₁.card < n := by omega
        have hdiff_nat : S.card - T₁.card = (S.card - T.card) + 1 := by omega
        have hdel : ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤
            ((linesWithPointsFor 4 (T₁ : Set ℝ²)).ncard : ℝ) +
              (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}).ncard : ℝ) := by
          exact_mod_cast erase_lines_le_93247 T p
        have hinv1 : ε * (S.card : ℝ) ^ 2 ≤
            ((linesWithPointsFor 4 (T₁ : Set ℝ²)).ncard : ℝ) +
              ((S.card - T₁.card : ℕ) : ℝ) * (ε / 2 * (S.card : ℝ)) := by
          rw [hdiff_nat, Nat.cast_add, Nat.cast_one]
          nlinarith
        obtain ⟨T', hT'1, hT'size, hT'deg⟩ := ih T₁.card hT1_lt T₁ rfl hT1_S hinv1
        exact ⟨T', hT'1.trans hT1_sub, hT'size, hT'deg⟩
  obtain ⟨T, hTS, hTsize, hTdeg⟩ := peel S.card S rfl (Finset.Subset.refl S) (by simpa using hdense)
  exact ⟨T, hTS, hTsize, hTdeg⟩


end OMA.P_Erdos101_erdos_101_R22_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R3.H1 :=
  OMA.P_Erdos101_erdos_101_R22_H2_R3_H1.h1_93247
