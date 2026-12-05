import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R3.H1: 2 ^ 5 is 1 mod 31, so the product is 1 + q mod 31; q = 31 is impossible

namespace OMA.P_Erdos1052_mod31

theorem step : ∀ q : ℕ, q.Prime →
    let d := fun x : ℕ => ordCompl[2] (1 + x)
    3 ≤ d (d q) → 32 ∣ 1 + q → 32 ∣ 1 + d q → ¬ 5 ∣ (1 + q).factorization 2 →
    1 ≤ (1 + q).factorization 2 % 5 ∧ (1 + q).factorization 2 % 5 ≤ 4 ∧
      (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1 := by
  intro q hq d hdd h32 h32' h5
  refine ⟨by omega, by omega, ?_⟩
  intro h
  have h32'' : 32 ∣ 1 + ordCompl[2] (1 + q) := h32'
  have h' : (2 ^ ((1 + q).factorization 2 % 5) * ordCompl[2] (1 + q)) % 31 = 1 := h
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hpow : 2 ^ (1 + q).factorization 2 % 31 = 2 ^ ((1 + q).factorization 2 % 5) % 31 := by
    conv_lhs => rw [← Nat.mod_add_div ((1 + q).factorization 2) 5, pow_add, pow_mul, Nat.mul_mod,
      Nat.pow_mod (2 ^ 5)]
    norm_num
  have h1 : (2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q)) % 31 = 1 := by
    rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
    exact h'
  rw [hm] at h1
  obtain ⟨c, hc⟩ : ∃ c, c = ordCompl[2] (1 + q) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 ^ (1 + q).factorization 2 := ⟨_, rfl⟩
  have hv : 2 ≤ 2 ^ (1 + q).factorization 2 :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (1 + q).factorization 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← hc] at h32'' hm
  rw [← hw] at hm hv
  have hq31 : 31 ∣ q := by omega
  have hq' := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 31) hq).mp hq31
  have h2 : 32 ≤ 1 + c := Nat.le_of_dvd (by omega) h32''
  have hc31 : 31 ≤ c := by omega
  have h3 := Nat.mul_le_mul hv hc31
  rw [hm] at h3
  omega

end OMA.P_Erdos1052_mod31

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3.H1 :=
  OMA.P_Erdos1052_mod31.step
