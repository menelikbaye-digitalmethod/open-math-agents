import OMAStatements.S_oeis_a253687
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253687.main) := by
  intro h
  have := h 9 (by norm_num)
  revert this
  decide +kernel
