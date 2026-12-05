import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2
-- Credit: @weed1231
-- n - n % p = p * (n / p), so (n - i) / p = n / p, and n / p ^ (r + 1) = n / p / p ^ r.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro n p i r h
  subst h
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h1 : n - n % p = p * (n / p) := by
      have := Nat.mod_add_div n p
      omega
    rw [h1, Nat.mul_div_cancel_left _ hp, Nat.div_div_eq_div_mul, pow_succ']
