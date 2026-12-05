import OMAStatements.S_oeis_a111338

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a111338.main := by
  intro n
  exact ⟨n, rfl⟩
