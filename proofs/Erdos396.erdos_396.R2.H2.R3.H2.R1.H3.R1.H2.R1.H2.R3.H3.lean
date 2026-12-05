import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H3 := by
  intro n p i hip hin hdiv
  have hrepr : n = p * ((n - i) / p) + i := by
    calc
      n = (n - i) + i := (Nat.sub_add_cancel hin).symm
      _ = p * ((n - i) / p) + i := by
        conv_lhs => arg 1; rw [(Nat.mul_div_cancel' hdiv).symm]
  rw [hrepr, Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hip
