import OMAStatements.S_oeis_a173061

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a173061.main := by
  intro n hn
  interval_cases n <;> norm_num [OMA.S_oeis_a173061.a]
