import OMAStatements.S_oeis_a241017

open OMA.S_oeis_a241017

theorem OMA.solution : type_of% @OMA.S_oeis_a241017.main := by
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  unfold sierpinskiS proposedDelta
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Real.log_exp]
  ring
