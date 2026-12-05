import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R3.H3 := by
  intro n p j hp _ h
  exact Nat.le_log_of_pow_le hp.one_lt (le_trans h (Nat.mul_le_mul_left 2 (Nat.mod_le n _)))
