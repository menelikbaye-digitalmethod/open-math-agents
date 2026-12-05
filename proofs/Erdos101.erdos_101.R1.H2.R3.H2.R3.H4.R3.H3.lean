import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R3.H4.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R3.H4.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3_H3

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

private lemma od_line_eq_of_two {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma od_card_P {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

private lemma od_lineSum (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = 4 * A.card := by
  rw [Finset.sum_congr rfl (fun L hL => od_card_P (hA L hL)), Finset.sum_const, smul_eq_mul, mul_comm]

private lemma od_incidence (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) := by
  constructor
  · rw [← od_lineSum S A hA]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  · intro p hp
    let F : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
    have hF3 : ∀ L ∈ A.filter (fun L => p ∈ L), (F L).card = 3 := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      have hpm : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
      dsimp only [F]
      rw [Finset.card_erase_of_mem hpm, od_card_P (hA L hLA)]
    have hdisj : ((A.filter (fun L => p ∈ L) : Finset _) :
        Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hL1)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hL2)
      exact hne (od_line_eq_of_two (hA L1 h1.1) (hA L2 h2.1) (Ne.symm hqp) h1.2
        (Finset.mem_filter.mp hq1').2 h2.2 (Finset.mem_filter.mp hq2').2)
    have hsub : (A.filter (fun L => p ∈ L)).biUnion F ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hq'⟩ := Finset.mem_erase.mp hm
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hq').1⟩
    have hbi : ((A.filter (fun L => p ∈ L)).biUnion F).card =
        3 * (A.filter (fun L => p ∈ L)).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF3, Finset.sum_const, smul_eq_mul,
        mul_comm]
    calc 3 * (A.filter (fun L => p ∈ L)).card
        = ((A.filter (fun L => p ∈ L)).biUnion F).card := hbi.symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hp

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3.H3 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3.H3
  intro S _ A hA p hp
  have h := (od_incidence S A hA).2 p hp
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

end ODStep_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3_H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3.H3 := ODStep_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3_H3.leaf
