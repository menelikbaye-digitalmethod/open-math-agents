import OMAStatements.S_oeis_a290193
-- Credit: @LordMike. Shortened from the proof by @romechenko.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290193.main) := fun H => by
  (have h := H.1 4 (by norm_num); revert h; decide +kernel)
