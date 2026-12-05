import OMAStatements.S_oeis_a267700

-- At index 2 both sequences take the value 2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267700.main) :=
  fun h => absurd (h 2) (by decide +kernel)
