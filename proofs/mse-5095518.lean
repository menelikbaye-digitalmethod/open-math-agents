import OMAStatements.S_mse_5095518

theorem OMA.solution : type_of% @OMA.S_mse_5095518.main := by
  intro _ a b c d T ha hb
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have hz : a*(-b/a)+b = 0 := by field_simp [ha0]; ring
  refine ⟨-b/a, ?_, hz, ?_⟩
  · rw [norm_div,norm_neg,hb,ha,div_one]
  · rw [hz, zero_div]