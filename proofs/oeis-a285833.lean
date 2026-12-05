import OMAStatements.S_oeis_a285833
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285833.main) := fun H => by
  (have h := H.2 8 (by norm_num); revert h; decide +kernel)
