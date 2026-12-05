import OMAStatements.S_oeis_a077026

-- At n = 1 the left sum has a single term and the right sum is empty.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a077026.main) := by
  intro h
  have lone := h 1 le_rfl
  norm_num [OMA.S_oeis_a077026.a, Finset.Icc_self] at lone
