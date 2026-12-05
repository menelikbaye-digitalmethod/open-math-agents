import OMAStatements.S_mo_322998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322998.main := by
  intro R M _ _ _ _ f hf
  exact LinearMap.bijective_of_ne_zero hf
