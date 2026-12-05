import OMAStatements.S_mo_209493

theorem OMA.solution : type_of% @OMA.S_mo_209493.main := by
  intro S T
  have central : S ^ 2 = -1 := by decide +kernel
  refine ⟨by simp [S, Matrix.det_fin_two], by simp [T, Matrix.det_fin_two],
    by decide +kernel, ?_, fun M => ?_⟩ <;> simp [central]
