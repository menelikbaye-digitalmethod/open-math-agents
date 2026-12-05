import OMAStatements.S_oeis_a065421

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a065421.main := by
  intro n hn
  have hn' : n < 9 := Finset.mem_range.mp hn
  interval_cases n <;> rfl
