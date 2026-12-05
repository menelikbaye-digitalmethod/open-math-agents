import OMAStatements.S_oeis_a221077

-- Check the proposed congruence directly at prime 2 and index 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221077.main) := fun h => absurd (h 2 1 Nat.prime_two le_rfl) (by decide +kernel)
