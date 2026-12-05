import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R3
-- Credit: @shtorin
-- H1 := ∀ n p j : ℕ, 0 < p → p ^ j ≤ 2 * ((n / p) % p ^ j) → p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H1 := by
  intro n p j hp h
  rw [pow_succ', Nat.mod_mul]
  have := Nat.mul_le_mul_left p h
  nlinarith [Nat.zero_le (n % p)]

