import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3_H3_R1

-- Copied from the accepted proof of step Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R1.H3.R1.H1.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3_H3_R1.H1 := by
  intro c S h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[c, 0], !₂[0, 1], fun p hp => ⟨p 1, ?_⟩⟩
  ext i; fin_cases i <;> simp [h p hp]
