import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H3_R1_H1_R1

/-! The supremum of the 2-adic valuations up to the cutoff gives a uniform bound. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H3_R1_H1_R1.H1 := by
  refine ⟨(Finset.range (10 ^ 24 + 1)).sup (padicValNat 2), ?_⟩
  intro n _ _ _ _ _ _ _ _ hn
  exact Finset.le_sup (f := padicValNat 2) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
