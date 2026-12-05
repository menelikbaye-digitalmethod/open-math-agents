import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ hDL
  exfalso
  have hd29 : 29 ∣ 1 + 11 ^ n.factorization 11 :=
    (by norm_num : 29 ∣ 1 + 11 ^ 14).trans (one_add_pow_dvd_of_odd_mul (z := 11) (e0 := 14) hp)
  have hmem29 : 29 ∈ (1 + 11 ^ n.factorization 11).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, hd29, by positivity⟩
  rcases hDL 29 hmem29 (by norm_num) with h | h | h <;> omega
