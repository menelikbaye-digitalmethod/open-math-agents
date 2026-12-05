import OMAReductions.R_mse_1426354_R1

-- Original proof: @AttaQ; related proof #28659: @marcusbuffett.
-- Compare exponentials directly to avoid repeated logarithm conversions.

open OMA.S_mse_1426354 Real

theorem OMA.solution : OMA.R_mse_1426354_R1.H1 := by
  intro n hn hσ
  have h (k : ℕ) : exp k ≤ (11 / 4 : ℝ) ^ k := by
    simpa only [← exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (exp_pos 1).le
        (show exp 1 ≤ 11 / 4 by linarith [exp_one_lt_d9]) k
  have hn' : (5040 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) + 1 ≤ exp (harmonic n : ℝ) := by
    exact_mod_cast (log_le_iff_le_exp (by positivity)).mp (log_add_one_le_harmonic n)
  have h8 : 8 ≤ (harmonic n : ℝ) := by
    apply exp_le_exp.mp
    have := h 8
    norm_num at this
    linarith
  have l : 2 ≤ log (harmonic n : ℝ) := by
    apply (le_log_iff_exp_le (by linarith)).mpr
    have := h 2
    norm_num at this
    linarith
  apply (show (ArithmeticFunction.sigma 1 n : ℝ) ≤ 2 * n by exact_mod_cast hσ).trans
  dsimp only [tailTerm]
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul (by linarith) l (by norm_num) (exp_pos _).le
