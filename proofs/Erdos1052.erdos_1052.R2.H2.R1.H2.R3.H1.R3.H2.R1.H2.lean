import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R1.H2 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hsq' : (p % 4) ^ 2 % 4 = 1 := by
    rcases h4 with h | h <;> simp [h]
  have hsq : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    exact hsq'
  have hpe : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h
    · rw [← two_mul, pow_mul, Nat.pow_mod, hsq] <;> simp
    · rw [Nat.pow_mod, h] <;> simp
  have hm : (1 + p ^ e) % 4 = 2 := by omega
  have hdecomp : 1 + p ^ e = 2 * ((1 + p ^ e) / 2) := by omega
  have hne : (1 + p ^ e) / 2 ≠ 0 := by omega
  have hnd : ¬ 2 ∣ (1 + p ^ e) / 2 := by omega
  rw [hdecomp, Nat.factorization_mul two_ne_zero hne, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnd] <;> simp
