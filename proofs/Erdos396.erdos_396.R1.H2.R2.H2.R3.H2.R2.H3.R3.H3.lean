import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3
-- Credit: @uchiha-asha

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3.H3 := fun n p j hp _ _ => Nat.le_log_of_pow_le hp.one_lt (by have := Nat.mod_le n (p ^ j); omega)
