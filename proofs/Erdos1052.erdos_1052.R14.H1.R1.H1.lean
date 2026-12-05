import OMAReductions.R_Erdos1052_erdos_1052_R14_H1_R1

-- Step Erdos1052.erdos_1052.R14.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R14.H1.R1
-- Credit: @Ciphore

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R14_H1_R1.H1 := by
  intro n
  constructor
  · rintro ⟨hs, hpos⟩
    refine ⟨hpos, ?_⟩
    rw [← OMA.R_Erdos1052_erdos_1052_R14.sum_udiv_eq_prod hpos.ne',
      OMA.R_Erdos1052_erdos_1052_R14.sum_udiv_eq_sum_proper_add hpos.ne', hs]
    omega
  · rintro ⟨hpos, hprod⟩
    refine ⟨?_, hpos⟩
    have hsum := OMA.R_Erdos1052_erdos_1052_R14.sum_udiv_eq_sum_proper_add hpos.ne'
    rw [OMA.R_Erdos1052_erdos_1052_R14.sum_udiv_eq_prod hpos.ne', hprod] at hsum
    omega
