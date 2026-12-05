import OMAStatements.S_mo_184588

theorem OMA.solution : type_of% @OMA.S_mo_184588.main := by
  intro E _ _ x ε hε
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have hpos : 0 < ‖x‖ + 1 := by linarith
  refine ⟨min (ε / 2) (1 / (‖x‖ + 1)), ?_, ?_, ?_⟩
  · exact lt_min (by linarith) (by positivity)
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · have ht : 0 < min (ε / 2) (1 / (‖x‖ + 1)) := lt_min (by linarith) (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have h1 : min (ε / 2) (1 / (‖x‖ + 1)) ≤ 1 / (‖x‖ + 1) := min_le_right _ _
    calc min (ε / 2) (1 / (‖x‖ + 1)) * ‖x‖ ≤ 1 / (‖x‖ + 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_right h1 hx
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one hpos]
          linarith
