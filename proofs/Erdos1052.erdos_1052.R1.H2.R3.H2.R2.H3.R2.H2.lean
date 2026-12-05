import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2
-- Same statement as an earlier step proved by this author; same proof.

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R2.H2 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hmod : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h4
    · have hsq : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> rw [h] <;> norm_num
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow] <;> norm_num
    · rw [Nat.pow_mod, h4, one_pow] <;> norm_num
  have hx : (1 + p ^ e) % 4 = 2 := by omega
  have hne : 1 + p ^ e ≠ 0 := by omega
  have h1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (by rw [pow_one]; omega)
  have h2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h =>
    absurd ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h) (by norm_num; omega)
  omega
