import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3_H3_R1
import Mathlib

namespace OMAProof59465H1
open EuclideanGeometry

theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3_H3_R1.H1 := by
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 0 c, EuclideanSpace.single 1 1, fun p hp => ⟨p 1, ?_⟩⟩
  have h := hS p hp
  ext i; fin_cases i <;> simp [h]

end OMAProof59465H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3_H3_R1.H1 := OMAProof59465H1.main
