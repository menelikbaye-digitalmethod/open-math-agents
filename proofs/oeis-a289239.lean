import OMAStatements.S_oeis_a289239
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289239.main) := by
  exact fun h => absurd (h 22) (by decide +kernel)
