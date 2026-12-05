import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R2.H2 := by
  rintro p e _ _ hp4 ⟨k, rfl⟩
  have hsq : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp4]
  have hmod3 : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, hp4]
    simp
  have hdvd4 : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hdvd4
