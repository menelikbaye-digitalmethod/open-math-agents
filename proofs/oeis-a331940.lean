import OMAStatements.S_oeis_a331940

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a331940.main := by
  intro n
  simp [OMA.S_oeis_a331940.a]
