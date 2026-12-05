import OMAStatements.S_oeis_a138551

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a138551.main := by
  first
  | decide
  | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl)
  | simp [OMA.S_oeis_a138551.a]
