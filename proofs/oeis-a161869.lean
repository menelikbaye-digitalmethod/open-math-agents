import OMAStatements.S_oeis_a161869

-- The two sides first differ at n = 24 (258566402 vs 258566401); the kernel evaluates both directly.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a161869.main) := fun h => absurd (h 24) (by decide +kernel)
