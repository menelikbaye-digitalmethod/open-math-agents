import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R2
-- Credit: @Pascallisch

namespace OMAProofH2Erdos101Lines

open EuclideanGeometry Finset
open scoped Classical

lemma card_filter_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have hc : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  rw [← hc, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

lemma eq_of_two {S : Finset ℝ²} {L M : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hM : M ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpL : p ∈ L) (hpM : p ∈ M) (hqL : q ∈ L) (hqM : q ∈ M) (hpq : p ≠ q) :
    L = M := by
  obtain ⟨a, -, b, -, -, rfl⟩ := hL.1
  obtain ⟨c, -, d, -, -, rfl⟩ := hM.1
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq,
    ← affineSpan_pair_eq_of_mem_of_mem_of_ne hpM hqM hpq]

theorem main_H2 : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2.H2 := by
  intro S A hA
  refine ⟨?_, ?_⟩
  · have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := A) (r := fun p L => p ∈ L)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at key
    rw [key, Finset.sum_congr rfl (fun L hL => card_filter_eq_four (hA L hL))]
    simp [mul_comm]
  · intro p hp
    set T := A.filter (fun L => p ∈ L) with hT
    have hdisj : (T : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => (S.filter (fun x => x ∈ L)).erase p) := by
      intro L hL M hM hLM
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxL hxM
      simp only [Finset.mem_erase, Finset.mem_filter] at hxL hxM
      have hL' := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
      have hM' := Finset.mem_filter.mp (Finset.mem_coe.mp hM)
      exact hLM (eq_of_two (hA L hL'.1) (hA M hM'.1) hL'.2 hM'.2 hxL.2.2 hxM.2.2
        (Ne.symm hxL.1))
    have hcard : (T.biUnion (fun L => (S.filter (fun x => x ∈ L)).erase p)).card = 3 * T.card := by
      rw [Finset.card_biUnion hdisj]
      rw [Finset.sum_congr rfl (g := fun _ => 3)]
      · simp [mul_comm]
      · intro L hL
        have hL' := Finset.mem_filter.mp hL
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hL'.2⟩),
          card_filter_eq_four (hA L hL'.1)]
    have hsub : T.biUnion (fun L => (S.filter (fun x => x ∈ L)).erase p) ⊆ S.erase p := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter] at hx
      obtain ⟨L, -, hx1, hx2, -⟩ := hx
      exact Finset.mem_erase.mpr ⟨hx1, hx2⟩
    have := Finset.card_le_card hsub
    rw [hcard, Finset.card_erase_of_mem hp] at this
    exact this

end OMAProofH2Erdos101Lines

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2.H2 := by
  exact OMAProofH2Erdos101Lines.main_H2
