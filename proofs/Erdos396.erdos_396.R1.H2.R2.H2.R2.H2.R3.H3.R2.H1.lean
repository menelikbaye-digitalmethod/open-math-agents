import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2.H1 :=
  fun _ _ _ h => Nat.factorization_eq_zero_of_not_dvd h
