import OMAStatements.S_mo_397297

theorem OMA.solution : type_of% @OMA.S_mo_397297.main := by
  intro x y
  simp [Matrix.charpoly_fin_two, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]