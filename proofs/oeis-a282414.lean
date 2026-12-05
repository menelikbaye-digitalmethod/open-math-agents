import OMAStatements.S_oeis_a282414
-- Credit: @LordMike. Shortened from the proof by @romechenko.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282414.main) := fun H => by
  (have h := H.2.2.1 5 (by norm_num); revert h; decide +kernel)
