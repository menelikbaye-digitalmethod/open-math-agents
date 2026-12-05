import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3_H3_R1
import Mathlib

namespace OMAProof59465H2
open EuclideanGeometry

theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3_H3_R1.H2 := by
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 1 c, EuclideanSpace.single 0 1, fun p hp => ⟨p 0, ?_⟩⟩
  have h := hS p hp
  ext i; fin_cases i <;> simp [h]

end OMAProof59465H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3_H3_R1.H2 := OMAProof59465H2.main
