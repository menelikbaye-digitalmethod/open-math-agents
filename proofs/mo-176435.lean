import OMAStatements.S_mo_176435

theorem OMA.solution : type_of% @OMA.S_mo_176435.main := by
  refine ⟨fun t => t, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨hasDerivAt_id t, hasDerivAt_const t 1⟩
  · rfl
  · rfl
  · norm_num