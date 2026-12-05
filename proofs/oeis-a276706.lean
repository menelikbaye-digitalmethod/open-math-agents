import OMAStatements.S_oeis_a276706

-- Shorter proof: @rodrigomirco (one tactic closes the goal).

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276706.main) := by
  grind
