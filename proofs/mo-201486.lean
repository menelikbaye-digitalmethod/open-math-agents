import OMAStatements.S_mo_201486
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201486.main := by
  refine ⟨fun x y h => ?_, 1 / Real.sqrt 2, 1 / Real.sqrt 2, ?_⟩
  · linarith [min_le_left (x ^ 2) (y ^ 2), min_le_right (x ^ 2) (y ^ 2)]
  · norm_num
