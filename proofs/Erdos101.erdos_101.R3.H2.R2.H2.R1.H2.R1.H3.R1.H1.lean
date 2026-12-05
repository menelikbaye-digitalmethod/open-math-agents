import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R1.H3.R1.H1
-- Credit: @dogaozden

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1_H3_R1.H1 := by
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 0 c, EuclideanSpace.single 1 1, fun p hp => ⟨p 1, ?_⟩⟩
  have h := hS p hp
  ext i
  fin_cases i <;> simp [h]

