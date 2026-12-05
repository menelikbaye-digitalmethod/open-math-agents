import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2_H4_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R2.H4.R1.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R3.H2.R1.H1 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2_H4_R1.H1 :=
  fun p n j hp _ h => Nat.le_log_of_pow_le hp.one_lt (by have := Nat.mod_le n (p ^ j); omega)
