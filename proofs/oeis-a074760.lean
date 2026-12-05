import OMAStatements.S_oeis_a074760

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a074760.main := by
  intro n
  unfold OMA.S_oeis_a074760.a
  by_cases h : n < 200
  · interval_cases n <;> decide
  · rw [List.getElem?_eq_none (by simp; omega)]
    decide
