import OMAStatements.S_mo_39255
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_39255.main := by
  intro n B v hB
  exact Matrix.det_add_replicateCol_mul_replicateRow hB _ _
