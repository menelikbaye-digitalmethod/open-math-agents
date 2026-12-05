import OMAStatements.S_oeis_a321534

-- Evaluate the two finite configuration counts together at n = 4.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321534.main) := fun h => absurd (h 4 (by decide)) (by decide +kernel)
