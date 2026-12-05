import OMAStatements.S_oeis_a267187
-- Credit: @LordMike. Shortened from the proof by @jes5199.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267187.main) := fun H => by
  (have h := H.1 8 (by norm_num); revert h; decide +kernel)
