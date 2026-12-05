import OMAStatements.S_oeis_a070056

-- Credit: @uchiha-asha
/-!
The statement as formalized fails at the instance n = 2.
The file instantiates the statement there and the kernel evaluates the closed proposition.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a070056.main) := fun h => (by decide +kernel : ¬_) (h 2)
