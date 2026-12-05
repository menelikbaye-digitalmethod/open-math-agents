import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R2.H3 := by
  refine ⟨1, ?_⟩
  rintro n _ ⟨hmod, _⟩ _ _
  dsimp only
  intro _ _
  by_contra! h
  have ha : n.factorization 2 ≠ 0 := by omega
  have hd : 2 ^ 2 ∣ n.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr (by omega)
  norm_num at hd
  omega
