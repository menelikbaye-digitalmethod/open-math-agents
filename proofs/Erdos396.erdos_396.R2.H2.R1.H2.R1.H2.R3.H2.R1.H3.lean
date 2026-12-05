import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R3.H2.R1.H3
-- Credit: @brandgoett2001

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R1.H3 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R1.H3
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  generalize p ^ j = q at hq ⊢
  have hd : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by
    linarith [Nat.mod_add_div n q]
  have he : 2 * n / q = 2 * (n / q) + 2 * (n % q) / q := by
    rw [hd, Nat.add_mul_div_left _ _ hq]; omega
  have hlt : 2 * (n % q) < 2 * q := by have := Nat.mod_lt n hq; omega
  have hle : 2 * (n % q) / q < 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  rw [he]
  constructor
  · intro h
    have : 1 ≤ 2 * (n % q) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    omega
  · intro h
    have h1 : 1 ≤ 2 * (n % q) / q := by omega
    have := (Nat.le_div_iff_mul_le hq).mp h1
    omega
