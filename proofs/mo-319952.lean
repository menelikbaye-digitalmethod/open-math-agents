import OMAStatements.S_mo_319952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319952.main :=
  fun _R _M _ _ _ I N hN hIN hI => Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I N hN hIN hI
