-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R1.H3.R1.H2
-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H2.R1.H2)

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1_H3_R1

/- Updated for the merged statement of H2. A unitary perfect number has unitary divisor sum 2n
(sum_udiv_of_isUnitaryPerfect), and that sum is ∏ (1 + p^e) (sum_udiv_eq_prod). Both lemmas are in the
merged ancestor reduction Erdos1052.erdos_1052.R2 (credited there to @adammcarter's R1), which this
step's reduction imports. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1_H3_R1.H2 := by
  intro n h
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne', hs]
