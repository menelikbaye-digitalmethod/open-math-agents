import OMAStatements.S_oeis_a233331

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a233331.main := by
  constructor
  · intro n
    simp [PowerSeries.coeff_mk]
  · intro n
    positivity
