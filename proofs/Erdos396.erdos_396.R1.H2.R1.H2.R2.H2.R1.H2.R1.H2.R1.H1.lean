import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Shorter proof: @br4ndyc0ke; first-solve credit is preserved.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro x p a b
  have h := (Nat.mul_le_mul_left_iff a (n := p) (m := 2 * (x / p))).symm
  rwa [Nat.mul_left_comm p 2, Nat.mul_div_cancel' b, ← pow_two] at h
