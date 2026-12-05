import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1.H1 := fun n q h => by
  have := Nat.mod_add_div n q
  rw [show 2 * n = 2 * (n % q) + q * (2 * (n / q)) by linarith, Nat.add_mul_div_left _ _ h]
  simp [Nat.div_pos_iff, h]
