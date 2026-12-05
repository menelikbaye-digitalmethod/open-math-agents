import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R2.H1 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have h1 := Nat.div_add_mod n (p ^ j)
  have h2 := Nat.mod_lt n hq
  have h3 : (2 * n) / p ^ j < 2 * (n / p ^ j) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith
  omega
