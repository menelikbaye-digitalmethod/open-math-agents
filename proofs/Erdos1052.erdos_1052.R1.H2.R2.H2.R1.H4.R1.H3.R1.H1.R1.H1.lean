import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1

-- Shorter proof: @br4ndyc0ke; first-solve credit is preserved.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro n
  constructor
  · intro hn
    exact ⟨hn.2, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn⟩
  · rintro ⟨hn, h⟩
    refine ⟨?_, hn⟩
    have hs := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hn.ne', h] at hs
    omega
