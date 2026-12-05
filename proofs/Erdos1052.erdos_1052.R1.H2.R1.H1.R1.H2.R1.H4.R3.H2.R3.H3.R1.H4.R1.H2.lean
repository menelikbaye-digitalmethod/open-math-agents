import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R1
-- Credit: @ProprietorIvan
-- H2 := ∀ n B : ℕ, 0 < n → 2 ^ n.factorization 2 ≤ B → n.factorization 2 ≤ Nat.log 2 B

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1.H2 := by
  intro n B _ h
  exact Nat.le_log_of_pow_le (by norm_num) h

