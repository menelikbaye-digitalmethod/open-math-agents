import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H2 := by
  intro n p i hi hd hp
  have h1 : p * ((n - i) / p) = n - i := Nat.mul_div_cancel' hd
  have h2 : p * p ≤ p * (2 * ((n - i) / p)) := Nat.mul_le_mul_left p hp
  have h3 : n - i ≤ n := Nat.sub_le n i
  rw [pow_two]
  calc p * p ≤ p * (2 * ((n - i) / p)) := h2
    _ = 2 * (p * ((n - i) / p)) := by ring
    _ = 2 * (n - i) := by rw [h1]
    _ ≤ 2 * n := by omega
