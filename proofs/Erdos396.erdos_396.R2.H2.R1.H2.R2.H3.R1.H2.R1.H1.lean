import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro n p i r hip hin ⟨c, hc⟩
  have hp : 0 < p := (Nat.zero_le i).trans_lt hip
  have hn : n = i + c * p := by
    have : p * c = c * p := mul_comm p c
    omega
  have hc' : n - i = c * p := by rw [hc, mul_comm]
  rw [hc', Nat.mul_div_cancel c hp, pow_succ', ← Nat.div_div_eq_div_mul, hn,
    Nat.add_mul_div_right i c hp, Nat.div_eq_of_lt hip, zero_add]
