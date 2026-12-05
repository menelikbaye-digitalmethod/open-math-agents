import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2_H2_R3.H1 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := by
    by_contra hc
    have hd : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h4 : (1 + p ^ e) % 4 = 2 := by
    rcases he with ⟨k, rfl⟩ | h
    · have hp4 : p ^ 2 % 4 = 1 := by
        have hcase : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hcase with h | h
        · rw [Nat.pow_mod, h]
        · rw [Nat.pow_mod, h]
      rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod, hp4, one_pow]
      norm_num
    · rw [Nat.add_mod, Nat.pow_mod, h, one_pow]
      norm_num
  have hm : 1 + p ^ e = 2 * (2 * ((1 + p ^ e) / 4) + 1) := by omega
  rw [hm, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega)]
