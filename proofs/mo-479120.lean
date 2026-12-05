import OMAStatements.S_mo_479120

-- Original disproof: @Genbox (#34009). This uses the smaller counterexample in
-- @Solfanbtc's pending proof #37914: h = 1, x = 2, t = 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479120.main) := by
  intro h
  have := h 1 2 1 (by decide) (by decide) (by decide)
  revert this
  decide
