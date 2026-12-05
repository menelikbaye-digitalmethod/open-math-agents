import OMAStatements.S_oeis_a289242
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289242.main) := by
  exact fun h => absurd (h 22) (by decide +kernel)
