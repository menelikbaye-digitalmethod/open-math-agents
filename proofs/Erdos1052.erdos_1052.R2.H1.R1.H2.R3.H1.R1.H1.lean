import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1

-- Shorter proof. Credit: @mhismail3. The two unitary-divisor lemmas are from the merged
-- reduction Erdos1052.erdos_1052.R2 (@ubuwaits, @adammcarter), reached through the import chain.

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1.H1 := fun _ h =>
  let ⟨hp, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  ⟨hp, (sum_udiv_eq_prod hp.ne').symm.trans hs⟩
