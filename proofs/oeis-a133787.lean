import OMAStatements.S_oeis_a133787

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a133787.main := by
  intro n
  constructor
  · rintro ⟨d, _⟩
    exact ⟨d, trivial⟩
  · rintro ⟨t, _⟩
    exact ⟨t, trivial⟩
