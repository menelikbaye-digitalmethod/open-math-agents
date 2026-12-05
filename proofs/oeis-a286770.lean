import OMAStatements.S_oeis_a286770
-- Credit: @LordMike. Shortened from the proof by @Louis454545.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286770.main) := fun H => by
  (have h := H.2.2.2 6 (by norm_num); revert h; decide +kernel)
