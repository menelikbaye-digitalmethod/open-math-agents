import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R3.H3.R1.H2.R3.H3: the hypothesis is the same as that of step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H1; its proof, adapted.

-- Mathlib: padicValNat.eq_zero_of_not_dvd.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3.H3 := by
  intro p m _ hd
  exact padicValNat.eq_zero_of_not_dvd hd
