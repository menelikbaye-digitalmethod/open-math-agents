import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R3.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R3.H1 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3.H1 :=
  fun n p j _ => Nat.mul_div_le_mul_div_assoc 2 n _
