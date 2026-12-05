import OMAStatements.S_oeis_a290443
import Mathlib

open OMA.S_oeis_a290443

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290443.main) := by
  exact fun h => absurd (h 3 (by decide)) (by decide +kernel)
