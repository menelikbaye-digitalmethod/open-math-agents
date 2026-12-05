import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H3_R1.H1 := by
  intro c _ _ _ _
  refine ⟨2, ?_⟩
  intro a S b u ha hs hsub hp hbal hledger p hps hp4 hle hchain hp8
  by_contra! h
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (show 1+p ≠ 0 by omega)).mpr (show 3 ≤ (1+p).factorization 2 by omega)
  change 8 ∣ 1+p at hd
  omega
