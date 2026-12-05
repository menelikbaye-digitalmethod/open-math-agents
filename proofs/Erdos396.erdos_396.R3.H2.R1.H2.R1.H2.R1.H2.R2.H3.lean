import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R2.H3 := by
  intro n p L hp hn hdvd j hj
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  obtain ⟨k, hk⟩ := dvd_trans (pow_dvd_pow p hjL) hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hpj2 : 2 ≤ p ^ j := by
    calc
      2 ≤ p ^ 1 := by simp [hp2]
      _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj1
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk
    · omega
  have hndecomp : n = (p ^ j - 1) + p ^ j * (k - 1) := by
    have hmul : p ^ j * k = p ^ j + p ^ j * (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega]
      ring
    omega
  have hlt : p ^ j - 1 < p ^ j := by omega
  rw [hndecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  omega
