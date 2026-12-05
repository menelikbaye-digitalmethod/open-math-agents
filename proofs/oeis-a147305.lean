import OMAStatements.S_oeis_a147305

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a147305.main := by
  intro n
  exact ⟨n, rfl⟩
