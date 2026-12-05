import OMAStatements.S_oeis_a338421

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a338421.main := by
  intro n _ _ h
  unfold OMA.S_oeis_a338421.a
  rw [if_pos h]
