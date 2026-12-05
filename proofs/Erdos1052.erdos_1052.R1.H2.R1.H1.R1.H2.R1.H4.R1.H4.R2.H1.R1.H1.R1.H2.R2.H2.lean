import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R1.H1.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R1.H1.R1.H2.R2
-- The hypotheses are inconsistent: 103 divides n and 13 divides 103 + 1, while every
-- prime divisor p of n other than z = 23 with 103 <= p and 13 | p + 1 must be at least 4549.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H2_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n _ z hz _ _ _ _ _ _ _ _ _ u _ _ _ _ _ hlarge hcore
  have hz23 : z = 23 := by simpa using hz
  have h103 : 103 ∣ n := hcore 103 (by simp)
  have hbad := hlarge 103 (by norm_num) h103 (by omega) (le_refl _) (by norm_num)
  omega
