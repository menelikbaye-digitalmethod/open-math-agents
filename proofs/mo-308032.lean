import OMAStatements.S_mo_308032
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_308032.main :=
  fun _ _ _ _ hp hq hpq => legendreSym.quadratic_reciprocity hp hq hpq
