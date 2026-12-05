import OMAStatements.S_oeis_a129454

-- Evaluate the finite table and the proposed valuation at n = p = 2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a129454.main) := fun h => absurd (h 2 2 Nat.prime_two) (by decide +kernel)
