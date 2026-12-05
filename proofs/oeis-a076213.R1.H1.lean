import OMAReductions.R_oeis_a076213_R1

theorem OMA.solution : OMA.R_oeis_a076213_R1.H1 := by
  rintro ⟨hcore, hB, hC, hD⟩
  refine ⟨?_, hB, hC, hD⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hcore k
  refine ⟨N, fun n hn => ?_⟩
  have h' := hN n hn
  have hR : ((k : ℝ) + 1) * |2 * (OMA.S_oeis_a076213.s n : ℝ) - (n : ℝ)| < 2 * (n : ℝ) := by
    have h2 := (Int.cast_lt (R := ℝ)).mpr h'
    push_cast at h2
    simpa using h2
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnn : (0 : ℝ) ≤ ((k : ℝ) + 1) * |2 * (OMA.S_oeis_a076213.s n : ℝ) - (n : ℝ)| := by
    positivity
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk1] at hk
    linarith
  rw [Real.dist_eq]
  have heq : (OMA.S_oeis_a076213.s n : ℝ) / n - 1 / 2
      = (2 * (OMA.S_oeis_a076213.s n : ℝ) - n) / (2 * n) := by
    field_simp
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  rw [heq, abs_div, abs_of_pos h2n, div_lt_iff₀ h2n]
  have hA := abs_nonneg (2 * (OMA.S_oeis_a076213.s n : ℝ) - (n : ℝ))
  have hm1 := mul_lt_mul_of_pos_left hR hε
  have hm2 := mul_le_mul_of_nonneg_right hk'.le hA
  nlinarith [hm1, hm2]
