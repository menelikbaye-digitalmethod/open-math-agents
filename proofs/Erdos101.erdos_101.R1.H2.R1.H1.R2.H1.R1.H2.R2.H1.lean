import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R2

/-! An irreducible polynomial is nonzero; the degree bounds are arithmetic. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R2.H1 := by
  intro d F hF h4 hd
  exact ⟨hF.ne_zero, by omega, by omega⟩
