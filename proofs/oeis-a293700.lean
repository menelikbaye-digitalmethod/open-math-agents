import OMAStatements.S_oeis_a293700

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a293700.main := by
  unfold OMA.S_oeis_a293700.a293700 OMA.S_oeis_a293700.a293700List
  decide +kernel
