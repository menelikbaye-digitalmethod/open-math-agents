import OMAStatements.S_oeis_a267873
-- Credit: @LordMike. Shortened from the proof by @rexmhall09.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267873.main) := fun H => by
  exact absurd (H.1 4 (by norm_num)) (by decide +kernel)
