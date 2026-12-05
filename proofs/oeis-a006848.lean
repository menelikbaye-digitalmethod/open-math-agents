import OMAStatements.S_oeis_a006848

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a006848.main := by
  intro n hn
  subst n
  rfl
