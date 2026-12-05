import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2

-- Problem: Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H2
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2.H2 := by
  intro n hn h3n
  have hn0 : n ≠ 0 := hn.2.ne'
  refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hpow : 3 ^ (2 * k + 1) % 4 = 3 := by
      have h9 : 3 ^ 2 % 4 = 1 := by norm_num
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h9, one_pow]
      norm_num
    rw [hk]
    have hdvd4 : 2 ^ 2 ∣ 1 + 3 ^ (2 * k + 1) := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]
      omega
    have hm0 : 1 + 3 ^ (2 * k + 1) ≠ 0 := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp hdvd4
  · rintro ⟨k, hk⟩
    have hpow : 3 ^ (k + k) % 4 = 1 := by
      have h9 : 3 ^ 2 % 4 = 1 := by norm_num
      rw [← two_mul, pow_mul, Nat.pow_mod, h9, one_pow]
      rfl
    rw [hk]
    have hm0 : 1 + 3 ^ (k + k) ≠ 0 := by omega
    have hdvd1 : 2 ^ 1 ∣ 1 + 3 ^ (k + k) := by
      rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega
    have hndvd2 : ¬ 2 ^ 2 ∣ 1 + 3 ^ (k + k) := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]; omega
    have hge1 : 1 ≤ (1 + 3 ^ (k + k)).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp hdvd1
    have hlt2 : ¬ 2 ≤ (1 + 3 ^ (k + k)).factorization 2 := fun h2 =>
      hndvd2 ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr h2)
    omega
