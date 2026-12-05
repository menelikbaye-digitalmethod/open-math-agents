import OMAStatements.S_mo_439145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439145.main :=
  fun _ h0 hd => Pell.exists_of_not_isSquare h0 hd
