import OMAStatements.S_mo_185742
import Mathlib

open OMA.S_mo_185742

theorem OMA.solution : type_of% @OMA.S_mo_185742.main := by
  unfold normalCount toMat
  refine ⟨?_, ?_⟩ <;> decide +kernel
