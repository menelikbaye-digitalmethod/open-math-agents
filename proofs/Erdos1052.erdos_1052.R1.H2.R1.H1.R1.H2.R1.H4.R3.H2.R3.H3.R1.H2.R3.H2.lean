import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H2.R3.H2: 2 ^ v ≤ n ≤ B gives v ≤ log₂ B.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3.H2 := by
  intro n B _ h1 h2
  exact Nat.le_log_of_pow_le (by norm_num) (h1.trans h2)
