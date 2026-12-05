import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R1

/-! The odd-prime count follows from the two-adic structure theorem in the parent chain. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R1.H2 := by
  intro n hn
  simpa only [Nat.factorization_def n Nat.prime_two] using
    (OMA.R_Erdos1052_erdos_1052_R6_H2_R3.upc_two_structure hn).2.2
