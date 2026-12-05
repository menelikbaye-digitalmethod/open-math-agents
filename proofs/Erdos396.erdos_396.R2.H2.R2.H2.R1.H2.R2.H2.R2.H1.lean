import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R2

/- Updated for the merged statement of H1: ⌊2n/q⌋ = 2⌊n/q⌋ + ⌊2(n mod q)/q⌋ and the last term is < 2. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R2.H1 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have e : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have := Nat.mod_add_div n (p ^ j); linarith
  have hlt : 2 * (n % p ^ j) / p ^ j < 2 :=
    Nat.div_lt_of_lt_mul (by have := Nat.mod_lt n hq; linarith)
  rw [e, Nat.add_mul_div_left _ _ hq]
  omega
