import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1

-- Shorter proof: @br4ndyc0ke; first-solve credit is preserved.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1.H1 := by
  intro p n j hp
  have hP := pow_pos hp j
  have hr := Nat.mod_lt n hP
  have h2n : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have hn := (Nat.mod_add_div n (p ^ j)).symm
    conv_lhs => rw [hn]
    ring
  rw [h2n, Nat.add_mul_div_left _ _ hP]
  split_ifs with h
  · rw [Nat.div_eq_of_lt_le (by omega : 1 * p^j ≤ 2 * (n % p^j)) (by omega : 2 * (n % p^j) < (1+1)*p^j)]; omega
  · rw [Nat.div_eq_of_lt (by omega : 2 * (n % p^j) < p^j)]; omega
