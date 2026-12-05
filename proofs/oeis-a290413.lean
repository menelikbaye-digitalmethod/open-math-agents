import OMAStatements.S_oeis_a290413
-- Credit: @LordMike. Shortened from the proof by @jaredwilder.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290413.main) := fun H => by
  (have h := H.2 8 (by norm_num); revert h; decide +kernel)
