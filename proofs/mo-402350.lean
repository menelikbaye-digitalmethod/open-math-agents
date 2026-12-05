import OMAStatements.S_mo_402350
theorem OMA.solution : type_of% @OMA.S_mo_402350.main := by
  intro R _ X
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
