import OMAStatements.S_oeis_a306600

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a306600.main := by
  intro n m h
  exact False.elim (Nat.not_lt_zero _ h)
