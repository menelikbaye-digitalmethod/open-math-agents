import OMAReductions.R_oeis_a306521_R1

open Filter

theorem OMA.solution : OMA.R_oeis_a306521_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h3 : ((((k : ℤ) + 1) * |4 * ((OMA.S_oeis_a306521.e n : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| : ℤ) : ℝ)
      < ((4 * ((n : ℕ) : ℤ) : ℤ) : ℝ) := Int.cast_lt.mpr h1
  have h2 : ((k : ℝ) + 1) * |4 * (OMA.S_oeis_a306521.e n : ℝ) - (n : ℝ)| < 4 * (n : ℝ) := by
    push_cast at h3
    simpa only [one_mul] using h3
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : 0 ≤ ((k : ℝ) + 1) * |4 * (OMA.S_oeis_a306521.e n : ℝ) - (n : ℝ)| := by positivity
    linarith
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  rw [Real.dist_eq]
  show |(OMA.S_oeis_a306521.e n : ℝ) / (n : ℝ) - 1 / 4| < ε
  have heq : (OMA.S_oeis_a306521.e n : ℝ) / (n : ℝ) - 1 / 4
      = (4 * (OMA.S_oeis_a306521.e n : ℝ) - (n : ℝ)) / (4 * (n : ℝ)) := by
    first
      | (field_simp; ring)
      | (rw [div_sub_div _ _ hn0' (by norm_num : (4 : ℝ) ≠ 0)]; ring)
      | (field_simp; done)
  have h4n : (0 : ℝ) < 4 * (n : ℝ) := by positivity
  rw [heq, abs_div, abs_of_pos h4n, div_lt_iff₀ h4n]
  have h5 : |4 * (OMA.S_oeis_a306521.e n : ℝ) - (n : ℝ)| < 4 * (n : ℝ) / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hk0]
    linarith
  calc |4 * (OMA.S_oeis_a306521.e n : ℝ) - (n : ℝ)| < 4 * (n : ℝ) / ((k : ℝ) + 1) := h5
    _ = (1 / ((k : ℝ) + 1)) * (4 * (n : ℝ)) := by ring
    _ ≤ ε * (4 * (n : ℝ)) := mul_le_mul_of_nonneg_right hk.le h4n.le
