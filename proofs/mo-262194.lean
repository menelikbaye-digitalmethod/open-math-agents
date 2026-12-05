import OMAStatements.S_mo_262194
import Mathlib
open OMA.S_mo_262194
theorem OMA.solution : type_of% @OMA.S_mo_262194.main := by
  refine ⟨?_, ?_, ?_⟩
  · have : numDerangements 3 = 2 := by decide
    rw [this]; decide +kernel
  · have : numDerangements 4 = 9 := by decide
    rw [this]; decide +kernel
  · have : numDerangements 5 = 44 := by decide
    rw [this]; decide +kernel
