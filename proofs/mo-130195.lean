import OMAStatements.S_mo_130195

-- Credit for the original counterexample: @marcusbuffett.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130195.main) := by
  intro h
  have := h 1 1 le_rfl (by norm_num)
  norm_num [odd_one, OMA.S_mo_130195.barnesG, Finset.prod_range_succ] at this
