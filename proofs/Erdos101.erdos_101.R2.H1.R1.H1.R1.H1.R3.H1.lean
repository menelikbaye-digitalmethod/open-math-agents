import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3
import Mathlib

/-! Bound four-point lines by counting distinct ordered point pairs. -/

namespace E101W47485H1
open EuclideanGeometry Finset
open scoped Classical

lemma line_eq_of_mem_lwp4 {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 S)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

lemma card_offDiag_pairs (T : Finset (EuclideanSpace ℝ (Fin 2))) :
    ((T ×ˢ T).filter (fun pq => pq.1 ≠ pq.2)).card = T.card * T.card - T.card := by
  have he : (T ×ˢ T).filter (fun pq => pq.1 ≠ pq.2) = T.offDiag := by
    ext pq
    simp [and_assoc]
  rw [he, Finset.offDiag_card]

end E101W47485H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3.H1 := by
  classical
  intro S A hA
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun L => ((S.filter (fun p => p ∈ L)) ×ˢ (S.filter (fun p => p ∈ L))).filter
      (fun pq => pq.1 ≠ pq.2)
  have hSL_card : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hnc := (hA L hL).2
    have hset : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) = (L : Set _) ∩ (S : Set _) := by
      ext x; simp [and_comm]
    rw [← Set.ncard_coe_finset, hset]
    exact hnc
  have hPL_card : ∀ L ∈ A, (P L).card = 12 := by
    intro L hL
    dsimp [P]
    rw [E101W47485H1.card_offDiag_pairs, hSL_card L hL]
  have hbi : (A.biUnion P).card = 12 * A.card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl hPL_card, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro L1 hL1 L2 hL2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨p, q⟩ hpq1 hpq2
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpq1 hpq2 hL1 hL2
      have e1 := E101W47485H1.line_eq_of_mem_lwp4 (hA L1 hL1) hpq1.1.1.2 hpq1.1.2.2 hpq1.2
      have e2 := E101W47485H1.line_eq_of_mem_lwp4 (hA L2 hL2) hpq2.1.1.2 hpq2.1.2.2 hpq2.2
      exact hne (e1.symm.trans e2)
  have hsub : A.biUnion P ⊆ (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2) := by
    refine Finset.biUnion_subset.mpr fun L _ ⟨p, q⟩ hpq => ?_
    simp only [P, Finset.mem_filter, Finset.mem_product] at hpq ⊢
    exact ⟨⟨hpq.1.1.1, hpq.1.2.1⟩, hpq.2⟩
  rw [← hbi, ← E101W47485H1.card_offDiag_pairs S]
  exact Finset.card_le_card hsub
