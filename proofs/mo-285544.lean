import OMAStatements.S_mo_285544

theorem OMA.solution : type_of% @OMA.S_mo_285544.main := by
  intro h
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  obtain ⟨l, m, H⟩ := h 2 1 N (by simp) (by simp [N, Matrix.det_fin_two]) (by
    intro i j
    simp only [inv_one]
    fin_cases i <;> fin_cases j <;>
      norm_num [N, Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two])
  rcases H with H | H <;> simpa [N] using H 0 1
