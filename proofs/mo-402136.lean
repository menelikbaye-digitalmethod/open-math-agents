import OMAStatements.S_mo_402136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402136.main := by
  intro G _ _ A B C
  exact Finset.ruzsa_triangle_inequality_sub_sub_sub A B C
