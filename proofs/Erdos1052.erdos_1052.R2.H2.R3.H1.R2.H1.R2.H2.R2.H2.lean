import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H2.R2.H2
-- Credit: @dogaozden

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2 hiding H1 H2 main

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R2.H2 := by
  intro p e hp hp2 h4 he
  obtain ⟨k, rfl⟩ := he
  have hsq : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, h4]
  have h1 : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, h4] <;> norm_num
  have hd : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := Nat.dvd_of_mod_eq_zero (by omega)
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp hd
