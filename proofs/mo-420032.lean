import OMAStatements.S_mo_420032
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420032.main :=
  fun _ _ f h => Fintype.exists_ne_map_eq_of_card_lt f (by simpa using h)
