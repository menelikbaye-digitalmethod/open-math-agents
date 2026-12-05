import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H1_R2.H3 := by
  intro a ha
  have hdvd2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  obtain ⟨k, hk⟩ := hdvd2
  refine ⟨?_, ⟨k, by omega⟩⟩
  have hndvd : ¬ 2 ∣ 1 + 2 ^ a := by omega
  exact Nat.factorization_eq_zero_of_not_dvd hndvd
