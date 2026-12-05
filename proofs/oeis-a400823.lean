import OMAStatements.S_oeis_a400823

open OMA.S_oeis_a400823

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a400823.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  show a (m + 6) = 13 * a (m + 5) - 44 * a (m + 4) + 28 * a (m + 3) + 5 * a (m + 2) - a (m + 1)
  rfl
