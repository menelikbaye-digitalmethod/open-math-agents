import OMAStatements.S_mo_316923
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_316923.main := by
  intro C _ _ _ T _ _
  apply (isIndObject_iff_preservesFiniteLimits (T ⋙ forget AddCommGrpCat)).mpr
  infer_instance
