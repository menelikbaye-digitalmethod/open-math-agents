import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H1
-- Credit: @dogaozden

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3.H1 := by
  intro S _ A hA L hL
  have h := hA L hL
  simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_setOf_eq, Set.mem_sep_iff] at h
  rw [← h.2, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [and_comm]

