import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H2_R1

/-- The logarithmic saving is unbounded: `K / log n → 0` as `n → ∞`. Given `K > 0` and `c > 0`,
take `N` beyond `exp (K / c)`. Then `log n > log (exp (K / c)) = K / c` for all `n ≥ N`
(the logarithm is strictly increasing on the positives), hence `K < c * log n` and finally
`K / log n < c`. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R1.H2 := by
  intro K c hK hc
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Real.exp ((K : ℝ) / c) < (N : ℝ) := exists_nat_gt _
  refine ⟨N, fun n hn => ?_⟩
  have hexpn : Real.exp (K / c) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hKc0 : (0 : ℝ) < K / c := div_pos hK hc
  have he1 : (1 : ℝ) < Real.exp (K / c) := Real.one_lt_exp_iff.mpr hKc0
  have hn1 : (1 : ℝ) < (n : ℝ) := lt_trans he1 hexpn
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog : Real.log (Real.exp (K / c)) < Real.log (n : ℝ) :=
    Real.log_lt_log (Real.exp_pos _) hexpn
  rw [Real.log_exp] at hlog
  have hK' : K < c * Real.log (n : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp hlog
  exact (div_lt_iff₀ hlogpos).mpr hK'
