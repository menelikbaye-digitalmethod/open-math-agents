import OMAReductions.R_Erdos159_erdos_159_R1_H1_R1

/-! Taking the `k`-th root of the moment bound gives the exponent `2 - 1/k`. -/

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H1_R1.H1 := by
  rintro ⟨k, A, hk, hA, hmoment⟩
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hk0 : k ≠ 0 := by omega
  refine ⟨(k : ℝ)⁻¹, (A : ℝ), inv_pos.mpr hkpos,
    inv_le_one_of_one_le₀ hkR, by exact_mod_cast hA, ?_⟩
  intro n m G S hn hcycle hcomplete hdeg hclique
  have h : (S.card : ℝ) ^ k ≤ (A : ℝ) ^ k * (n : ℝ) ^ (2 * k - 1) := by
    exact_mod_cast hmoment n m G S hn hcycle hcomplete hdeg hclique
  have hexp : ((2 * k - 1 : ℕ) : ℝ) * (k : ℝ)⁻¹ = 2 - (k : ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    field_simp [hkpos.ne']
  have hroot := Real.rpow_le_rpow (by positivity) h (inv_nonneg.mpr hkpos.le)
  rwa [Real.mul_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg S.card) hk0,
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg A) hk0,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg n), hexp] at hroot
