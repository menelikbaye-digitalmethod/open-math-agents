import OMAStatements.S_oeis_a232193

-- Already n = 1 fails: the semantic mean is 1 while the proposed sum is 3/2; the kernel evaluates both sides.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a232193.main) := fun h =>
  absurd (h 1 le_rfl) (by decide +kernel)
