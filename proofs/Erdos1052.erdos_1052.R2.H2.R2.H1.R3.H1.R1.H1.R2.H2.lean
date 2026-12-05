import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H1_R2.H2 := by
  intro p e _ _ hp4 hodd
  obtain ⟨k, hk⟩ := hodd
  have hsq : p ^ 2 % 4 = 1 := by
    rw [sq, Nat.mul_mod, hp4]
  have hpow : p ^ e % 4 = 3 := by
    rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, pow_one, hp4]
    decide
  have hdvd : 2 ^ 2 ∣ 1 + p ^ e := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd
