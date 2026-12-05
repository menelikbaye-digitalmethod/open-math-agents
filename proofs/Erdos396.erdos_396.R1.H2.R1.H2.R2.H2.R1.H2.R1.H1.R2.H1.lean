import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro x p hdiv hle
  by_cases hp : 0 < p
  · have hmul : p * (x / p) = x := Nat.mul_div_cancel' hdiv
    have hprod : p * (2 * (x / p)) = 2 * x := by
      calc
        p * (2 * (x / p)) = 2 * (p * (x / p)) := by ring
        _ = 2 * x := by rw [hmul]
    have := Nat.mul_le_mul_left p hle
    rw [hprod, ← pow_two] at this
    exact this
  · have hp0 : p = 0 := by omega
    rw [hp0, pow_two, Nat.zero_mul]
    exact Nat.zero_le _
