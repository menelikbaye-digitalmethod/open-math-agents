import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro t i hi
  have hi18 : i + 1 ≤ 18 := by
    have := Finset.mem_range.mp hi
    omega
  have hdiv : (2431 * Nat.factorial 18) / 18 ≤ (2431 * Nat.factorial 18) / (i + 1) :=
    Nat.div_le_div_left hi18 (Nat.succ_pos i)
  have hmul : (2431 * Nat.factorial 18) / (i + 1) ≤ (2431 * Nat.factorial 18) / (i + 1) * (t + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have hbase : 2 * 18 ^ 2 + 1 ≤ (2431 * Nat.factorial 18) / 18 := by decide
  omega
