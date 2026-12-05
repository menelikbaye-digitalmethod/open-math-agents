import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R3
-- Credit: @futurum-dev

/-! If the base-p digit of n at position r is at least p / 2, then j = r + 1 is a carry position:
n mod p^(r+1) = n mod p^r + p^r * digit >= p^r * digit, and 2 p^r digit >= p^(r+1). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R3.H1 := by
  rintro p n hp ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  have h1 : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr
  nlinarith [h1, Nat.zero_le (n % p ^ r)]
