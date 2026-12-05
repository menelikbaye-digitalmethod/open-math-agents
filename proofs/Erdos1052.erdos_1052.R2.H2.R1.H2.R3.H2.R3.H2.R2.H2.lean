import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R2

/-!
# Surplus two-adic valuation

If `p` is an odd prime with `p ≡ 3 mod 4` and `e` is odd, then `p ^ e ≡ 3 mod 4`, so
`1 + p ^ e` is divisible by `4`, whence its two-adic valuation is at least `2`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R2.H2 := by
  intro p e hp h2 hmod hodd
  obtain ⟨k, hk⟩ := hodd
  have hsq : (p * p) % 4 = 1 := by
    rw [Nat.mul_mod, hmod]
  have hsqmod : (p * p) ≡ 1 [MOD 4] := hsq
  have hmodsq : ((p * p) ^ k) % 4 = 1 := by
    have h : ((p * p) ^ k) % 4 = (1 ^ k) % 4 := Nat.ModEq.pow k hsqmod
    simpa using h
  have hpp : p ^ (k + k) = (p * p) ^ k := by
    rw [mul_pow, ← pow_add]
  have hpe : (p ^ (k + k + 1)) % 4 = 3 := by
    have h1 : p ^ (k + k + 1) = p ^ (k + k) * p := by rw [pow_succ]
    have h2' : p ^ (k + k) * p % 4 = (p ^ (k + k) % 4) * (p % 4) % 4 := by
      rw [Nat.mul_mod]
    rw [h1, h2', hpp, hmodsq, hmod]
  have hk' : e = k + k + 1 := by omega
  rw [hk']
  have hnz : 1 + p ^ (k + k + 1) ≠ 0 := by omega
  have h22 : (2 : ℕ) ^ 2 ∣ 1 + p ^ (k + k + 1) := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    have hd : 4 ∣ 1 + p ^ (k + k + 1) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have : (1 + p ^ (k + k + 1)) % 4 = 0 := by
        rw [Nat.add_mod, hpe]
      exact this
    rwa [← h4]
  rw [Nat.factorization_def (n := 1 + p ^ (k + k + 1)) (by decide)]
  have hk2 : (2 : ℕ) ≠ 1 := by decide
  exact (Nat.pow_dvd_iff_le_padicValNat hk2 hnz).mp h22
