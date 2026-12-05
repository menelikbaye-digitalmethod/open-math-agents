import OMAReductions.R_oeis_a268343_R1

/-! The prime-counting estimates give the desired relative density. -/

open Filter OMA.S_oeis_a268343

theorem OMA.solution : OMA.R_oeis_a268343_R1.H1 := by
  intro h
  refine Metric.tendsto_atTop.2 ?_
  intro e he
  obtain ⟨k, hk⟩ := exists_nat_gt e⁻¹
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, ?_⟩
  intro x hx
  let p := Nat.primeCounting x
  have hZ := hN x hx
  change ((k : ℤ) + 1) * |4 * (hermitCount x : ℤ) - 1 * (p : ℤ)| < 4 * (p : ℤ) at hZ
  simp only [one_mul] at hZ
  have hnonneg : 0 ≤ ((k : ℤ) + 1) * |4 * (hermitCount x : ℤ) - (p : ℤ)| :=
    mul_nonneg (by positivity) (abs_nonneg _)
  have hpZ : 0 < (p : ℤ) := by omega
  have hppos : 0 < (p : ℝ) := by exact_mod_cast hpZ
  have hkpos : 0 < (k : ℝ) + 1 := by positivity
  have hs : 1 / ((k : ℝ) + 1) < e := by
    apply (div_lt_iff₀ hkpos).2
    have hh := mul_lt_mul_of_pos_left (show e⁻¹ < (k : ℝ) + 1 by linarith) he
    rwa [mul_inv_cancel₀ he.ne'] at hh
  have hcast : ((k : ℝ) + 1) * |4 * (hermitCount x : ℝ) - (p : ℝ)| < 4 * (p : ℝ) := by
    exact_mod_cast hZ
  change dist ((hermitCount x : ℝ) / p) (1 / 4) < e
  have hcalc : (hermitCount x : ℝ) / p - 1 / 4 =
      (4 * (hermitCount x : ℝ) - (p : ℝ)) / (4 * (p : ℝ)) := by
    field_simp
  rw [Real.dist_eq, hcalc, abs_div, abs_of_pos (show 0 < (4 : ℝ) * (p : ℝ) by positivity)]
  apply lt_trans _ hs
  apply (div_lt_div_iff₀ (by positivity : 0 < (4 : ℝ) * (p : ℝ)) hkpos).2
  simpa only [one_mul, mul_comm] using hcast
