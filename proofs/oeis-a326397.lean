import OMAStatements.S_oeis_a326397

-- Credit: @uchiha-asha
-- At n = 5 the two formulas for T(n, n-3) give different values.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a326397.main) := fun h => by
  linarith [h.2.1 5 (by decide), h.2.2 5 (by decide)]
