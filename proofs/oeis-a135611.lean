import OMAStatements.S_oeis_a135611

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a135611.main) := by
  have h₂ : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h₃ : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  intro h
  linarith [Real.pi_lt_d4]
