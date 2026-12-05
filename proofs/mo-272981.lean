import OMAStatements.S_mo_272981

theorem OMA.solution : type_of% @OMA.S_mo_272981.main := by
  intro n r a
  rw [Matrix.diagonal_mul_diagonal, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  show _ = Real.exp (a i) ^ r i
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    mul_comm (a i)]
