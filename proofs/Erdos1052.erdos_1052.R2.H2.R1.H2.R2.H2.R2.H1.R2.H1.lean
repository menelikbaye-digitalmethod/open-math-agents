import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R2

-- Credit: @eltociear
-- gcd(1 + x, x) = gcd(1, x) = 1 (Nat.coprime_add_self_left).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R2.H1 := fun _ _ =>
  Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
