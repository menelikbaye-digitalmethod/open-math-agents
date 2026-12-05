import OMAStatements.S_oeis_a061313

-- Check the counterexample from the merged proof directly.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a061313.main) := fun h => absurd (h 1 (by decide)) (by decide +kernel)
