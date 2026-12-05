import OMAStatements.S_mo_298511

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298511.main) := by
  intro h
  obtain ⟨xs, xu, _, h1, _, _, _⟩ := h (-1) 10 1 (by norm_num) (by norm_num)
  have := Real.add_one_le_exp xs
  linarith
