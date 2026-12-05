import OMAStatements.S_oeis_a398367

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a398367.main := by
  intro n
  unfold OMA.S_oeis_a398367.a
  split <;> omega
