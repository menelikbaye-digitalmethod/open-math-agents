import OMAStatements.S_oeis_a053510

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a053510.main := by
  intro n hn hb
  interval_cases n <;> decide
