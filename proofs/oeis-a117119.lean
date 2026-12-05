import OMAStatements.S_oeis_a117119

open OMA.S_oeis_a117119 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a117119.main) := fun H =>
  (H 164 (by norm_num)).2.not_ge (by decide +kernel)
