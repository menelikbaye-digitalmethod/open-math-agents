import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R2.H1: v is at least 5 and 3 mod 4 so at least 7; the smallest admissible prime r is 13; 1 + q is at least 128 * 13

namespace OMA.P_Erdos1052_seedlower

theorem step : ∀ q : ℕ,
    let r := ordCompl[2] (1 + q)
    r.Prime → 32 ∣ 1 + q → (1 + q).factorization 2 % 4 = 3 →
    r % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 3) →
    7 ≤ (1 + q).factorization 2 ∧ 128 ∣ 1 + q ∧ 13 ≤ r ∧ 1663 ≤ q := by
  intro q r hr h32 hv4 hr3 hr5
  have hm0 : 1 + q ≠ 0 := by omega
  have h5 : 5 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp (by
      have h : (2 : ℕ) ^ 5 = 32 := by norm_num
      rw [h]
      exact h32)
  have hm : 2 ^ (1 + q).factorization 2 * r = 1 + q := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hr1 : r ≠ 1 := hr.ne_one
  clear_value r
  obtain ⟨v, hv⟩ : ∃ v, v = (1 + q).factorization 2 := ⟨_, rfl⟩
  rw [← hv] at h5 hv4 hm ⊢
  have h7 : 7 ≤ v := by omega
  have hr13 : 13 ≤ r := by omega
  have h128 : (128 : ℕ) ∣ 2 ^ v := Dvd.dvd.trans (by norm_num : (128 : ℕ) ∣ 2 ^ 7) (pow_dvd_pow 2 h7)
  have hd : 128 ∣ 1 + q := by
    rw [← hm]
    exact Dvd.dvd.mul_right h128 r
  have hge : 128 * 13 ≤ 2 ^ v * r := Nat.mul_le_mul (Nat.le_of_dvd (by positivity) h128) hr13
  rw [hm] at hge
  exact ⟨h7, hd, hr13, by omega⟩

end OMA.P_Erdos1052_seedlower

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2.H1 :=
  OMA.P_Erdos1052_seedlower.step
