-- retrigger check-proof
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R2.H3 := by
  intro a ha
  have he : Even (2 ^ a) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  refine ⟨?_, Even.add_one he⟩
  · have hnot : ¬ 2 ∣ 1 + 2 ^ a := by
      rw [add_comm, ← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact Even.add_one he
    exact Nat.factorization_eq_zero_of_not_dvd hnot

-- retrigger check
-- retrigger check
