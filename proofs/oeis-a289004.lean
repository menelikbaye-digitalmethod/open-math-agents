import OMAStatements.S_oeis_a289004

open OMA.S_oeis_a289004 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289004.main) := fun h =>
  (show reference 22 ≠ (word 22).length by decide +kernel) (h 22).symm
