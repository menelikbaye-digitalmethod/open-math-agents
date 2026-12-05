import OMAStatements.S_mo_133973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133973.main :=
  fun _ _ _ _ _ P Q => MulAction.exists_smul_eq _ P Q
