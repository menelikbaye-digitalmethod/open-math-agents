import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R3
-- Credit: @cristianuibar
-- Floor jump 2*(c/p^j) < (2*c)/p^j forces a carry: p^j ≤ 2*(c % p^j).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H2 := by
  intro c p j hp hjump
  by_contra hlt
  have hsmall : 2 * (c % p ^ j) < p ^ j := by omega
  have hpos : 0 < p ^ j := pow_pos hp j
  have h2c : 2 * c = p ^ j * (2 * (c / p ^ j)) + 2 * (c % p ^ j) := by
    calc 2 * c = 2 * (p ^ j * (c / p ^ j) + c % p ^ j) := by rw [Nat.div_add_mod]
      _ = p ^ j * (2 * (c / p ^ j)) + 2 * (c % p ^ j) := by ring
  have hquot : (2 * c) / p ^ j = 2 * (c / p ^ j) := by
    rw [h2c, Nat.mul_add_div hpos, Nat.div_eq_of_lt hsmall, add_zero]
  omega
