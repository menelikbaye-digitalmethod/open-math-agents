import OMAStatements.S_oeis_a394981

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394981.main) := by
  intro h
  have h1 : OMA.S_oeis_a394981.count 2 = 4 * OMA.S_oeis_a394981.count 1 := h 1 le_rfl rfl
  have hval : OMA.S_oeis_a394981.count 2 ≠ 4 * OMA.S_oeis_a394981.count 1 := by decide
  exact hval h1
