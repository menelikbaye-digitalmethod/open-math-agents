import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro B p d hd hle
  by_contra hb
  have hp : 0 < p := by omega
  have hB : p ≤ B := le_of_not_gt hb
  have hpd : p + d < 2 * p := by omega
  have hmul : p * (p + d) < p * (2 * p) := Nat.mul_lt_mul_of_pos_left hpd hp
  have heq : p * (2 * p) = 2 * (p * p) := by ring
  have hBB : p * p ≤ B * B := Nat.mul_le_mul hB hB
  have h2 : 2 * (p * p) ≤ 2 * (B * B) := Nat.mul_le_mul_left 2 hBB
  have hlt : p * (p + d) < 2 * B ^ 2 := by
    rw [Nat.pow_two]
    exact lt_of_lt_of_le (heq ▸ hmul) h2
  exact lt_irrefl _ (lt_of_le_of_lt hle hlt)
