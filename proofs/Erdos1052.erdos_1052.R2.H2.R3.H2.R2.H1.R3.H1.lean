import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H1: 32 divides 1 + q so the 2-part is at least 32 and the odd part r satisfies 32 r at most 1 + q

namespace OMA.P_Erdos1052_seedsize

theorem step : ∀ q : ℕ, 3 ≤ ordCompl[2] (1 + q) → 32 ∣ 1 + q →
    let r := ordCompl[2] (1 + q)
    5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q := by
  intro q hr h32 r
  have hm0 : 1 + q ≠ 0 := by omega
  have h5 : 5 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp (by
      have h : (2 : ℕ) ^ 5 = 32 := by norm_num
      rw [h]
      exact h32)
  have h6 : 32 ≤ 2 ^ (1 + q).factorization 2 :=
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (1 + q).factorization 2 := Nat.pow_le_pow_right (by norm_num) h5
  have h7 : 2 ^ (1 + q).factorization 2 * r = 1 + q := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have h8 : 32 * r ≤ 1 + q :=
    calc 32 * r ≤ 2 ^ (1 + q).factorization 2 * r := Nat.mul_le_mul_right _ h6
      _ = 1 + q := h7
  have h9 : ¬ 2 ∣ r := Nat.not_dvd_ordCompl Nat.prime_two hm0
  have hr3 : 3 ≤ r := hr
  refine ⟨h5, Nat.odd_iff.mpr (by omega), h8, by omega⟩

end OMA.P_Erdos1052_seedsize

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3.H1 :=
  OMA.P_Erdos1052_seedsize.step
