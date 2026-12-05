import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2.H1 := by
  intro p q e _ hdvd
  have hzero := (ZMod.natCast_eq_zero_iff (1 + q ^ e) p).2 hdvd
  push_cast at hzero
  have hpow : (q : ZMod p) ^ e = -1 := by
    linear_combination hzero
  apply orderOf_dvd_of_pow_eq_one
  rw [two_mul, pow_add, hpow]
  simp
