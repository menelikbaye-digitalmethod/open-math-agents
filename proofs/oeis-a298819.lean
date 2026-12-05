import OMAStatements.S_oeis_a298819

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a298819.main := by
  intro k h1 h2
  interval_cases k <;> decide
