import OMAStatements.S_mo_39239
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_39239.main :=
  fun x y z hx hy hz => fermatLastTheoremFour x y z (by omega) (by omega) (by omega)
