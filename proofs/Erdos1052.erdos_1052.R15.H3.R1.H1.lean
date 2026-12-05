import OMAReductions.R_Erdos1052_erdos_1052_R15_H3_R1

-- Step Erdos1052.erdos_1052.R15.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R15.H3.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R15_H3_R1.H1 := by
  intro n
  constructor
  · intro h
    obtain ⟨hp, hs⟩ := OMA.R_Erdos1052_erdos_1052_R15.sum_udiv_of_isUnitaryPerfect h
    exact ⟨hp, by rwa [OMA.R_Erdos1052_erdos_1052_R15.sum_udiv_eq_prod hp.ne.symm] at hs⟩
  · rintro ⟨hp, hs⟩
    rw [← OMA.R_Erdos1052_erdos_1052_R15.sum_udiv_eq_prod hp.ne.symm,
      ← Finset.sum_erase_add _ _ (OMA.R_Erdos1052_erdos_1052_R15.self_mem_udiv hp.ne.symm),
      ← OMA.R_Erdos1052_erdos_1052_R15.proper_eq_erase] at hs
    exact ⟨by omega, hp⟩
