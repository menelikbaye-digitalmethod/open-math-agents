import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro n p i h h' d
  simpa [Nat.ModEq, Nat.mod_eq_of_lt h, eq_comm] using (Nat.modEq_iff_dvd' h').2 d
