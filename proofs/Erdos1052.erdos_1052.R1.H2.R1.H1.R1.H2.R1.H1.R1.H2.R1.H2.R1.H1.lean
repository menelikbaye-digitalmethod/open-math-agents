import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Shorter proof of the finite-support bound. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  choose F hF using fun k => (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).bddAbove
  exact ⟨F, fun n hn => hF n.primeFactors.card ⟨hn, rfl⟩⟩
