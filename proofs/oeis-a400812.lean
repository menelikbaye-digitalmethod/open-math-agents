import OMAStatements.S_oeis_a400812

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a400812.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h1 : m + 5 - 1 = m + 4 := by omega
  have h2 : m + 5 - 2 = m + 3 := by omega
  have h3 : m + 5 - 3 = m + 2 := by omega
  have h4 : m + 5 - 4 = m + 1 := by omega
  have h5 : m + 5 - 5 = m := by omega
  rw [h1, h2, h3, h4, h5]
  rfl
