import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H2 := fun n p j hp hj h => by
  have q := pow_pos hp.pos j
  have := Nat.mod_add_div n (p ^ j)
  have := Nat.pow_le_pow_right hp.pos hj
  have := Nat.mod_le n (p ^ j)
  refine ⟨by omega, ?_⟩
  rw [show 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) by linarith, Nat.add_mul_div_left _ _ q]
  simp [Nat.div_pos_iff, h, q]
