import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R3
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H3.R3.H1
-- Credit: @dogaozden

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R3.H1 := by
  intro S _ A hA
  have c4 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have h := hA L hL
    simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_setOf_eq, Set.mem_sep_iff] at h
    rw [← h.2, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [and_comm]
  rw [Finset.sum_congr rfl c4, Finset.sum_const, smul_eq_mul, mul_comm]
