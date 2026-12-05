import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R1.H3
-- Credit: @dogaozden

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1.H3 := by
  intro S A hA L₁ h1 L₂ h2 hne
  by_contra hc
  push_neg at hc
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hc
  simp only [Finset.mem_inter, Finset.mem_filter] at hp hq
  have key : ∀ (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) →
      p ∈ L → q ∈ L → line[ℝ, p, q] = L := by
    intro L hL hpL hqL
    simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_setOf_eq, Set.mem_sep_iff] at hL
    obtain ⟨⟨a, -, b, -, hab, rfl⟩, -⟩ := hL
    have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_pair_le_of_mem_of_mem hpL hqL
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]
  exact hne ((key L₁ (hA L₁ h1) hp.1.2 hq.1.2).symm.trans (key L₂ (hA L₂ h2) hp.2.2 hq.2.2))

