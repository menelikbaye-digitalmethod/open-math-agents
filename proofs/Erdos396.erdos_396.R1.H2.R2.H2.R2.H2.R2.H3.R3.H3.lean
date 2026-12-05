import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3.H3 := fun n p j hp _ h =>
  Nat.le_log_of_pow_le hp.one_lt (h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))))
