import OMAStatements.S_oeis_a144437

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a144437.main := by
  intro n _
  simp [OMA.S_oeis_a144437.a, Nat.add_mod_right]
