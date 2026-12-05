import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R2.H2.R1.H1
-- Credit: @dogaozden

open EuclideanGeometry Finset MvPolynomial
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R1.H1 := by
  intro S _ A hA L hL
  have h := hA L hL
  simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_setOf_eq, Set.mem_sep_iff] at h
  rw [← h.2, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [and_comm]

