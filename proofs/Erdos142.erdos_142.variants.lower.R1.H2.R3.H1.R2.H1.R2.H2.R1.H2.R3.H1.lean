import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R3.H1 := by
  intro k N hk hN
  have hne : k * N ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k * N) hne
  exact ⟨p, hp, hlt, by simpa [mul_assoc] using hle⟩
