import OMAStatements.S_oeis_a273312
-- Credit: @LordMike. Shortened from the proof by @justusklocke-cloud.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a273312.main) := fun H => by
  (have h := H.2.2.2.1 4 (by norm_num); revert h; decide +kernel)
