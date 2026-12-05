-- Wake the proof check. The path filter ignores an empty commit.
import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2.H1 := by
  intro p n j hp _ h
  apply Nat.le_log_of_pow_le hp.one_lt
  have hmod : n % p ^ j ≤ n := Nat.mod_le _ _
  omega

-- retrigger check
-- retrigger check
