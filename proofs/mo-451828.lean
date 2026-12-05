import OMAStatements.S_mo_451828


theorem OMA.solution : type_of% @OMA.S_mo_451828.main := by
  intro b
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hi : b⁻¹ = (3 - Real.sqrt 5) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [b]
    nlinarith only [hs]
  rw [hi]
  dsimp [b]
  repeat' constructor
  all_goals nlinarith only [hs]
