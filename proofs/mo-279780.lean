import OMAStatements.S_mo_279780
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279780.main := by
  intro K _ _ _ W
  exact WeierstrassCurve.exists_variableChange_isShortNF W
