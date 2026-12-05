import OMAStatements.S_oeis_a056169

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a056169.main := by
  intro n
  exact Finset.card_filter_le _ _
