import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3
import Mathlib
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3.H1 := by

  intro p e hp hp2
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  constructor
  · intro hcase
    have hmod4 : (1 + p ^ e) % 4 = 2 := by
      rcases hcase with ⟨k, rfl⟩ | hp4
      · have hpk_odd : p ^ k % 2 = 1 := by rw [Nat.pow_mod, hp_odd, one_pow]; rfl
        have hpk4 : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by omega
        rw [pow_add, Nat.add_mod, Nat.mul_mod]
        rcases hpk4 with h | h <;> simp [h]
      · have hpe4 : p ^ e % 4 = 1 := by rw [Nat.pow_mod, hp4, one_pow]; rfl
        rw [Nat.add_mod, hpe4]
    have hne : 1 + p ^ e ≠ 0 := by omega
    have h1 : 1 ≤ (1 + p ^ e).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (by omega)
    have h2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 :=
      mt (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr (by omega)
    omega
  · rintro ⟨⟨k, rfl⟩, hp4⟩
    have hmod4 : (1 + p ^ (2 * k + 1)) % 4 = 0 := by
      have hp2m : (p ^ 2) % 4 = 1 := by rw [pow_two, Nat.mul_mod, hp4]
      have hpow : p ^ (2 * k + 1) % 4 = 3 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), hp2m, one_pow, hp4]
        decide
      rw [Nat.add_mod, hpow]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega)
