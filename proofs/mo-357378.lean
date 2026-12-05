import OMAStatements.S_mo_357378
import Mathlib

open OMA.S_mo_357378

theorem OMA.solution : type_of% @OMA.S_mo_357378.main := by
  refine ⟨?_, ?_⟩
  · intro a y _
    have key : (((a : ℚ) - 1) / 2) ^ 3 + (((a : ℚ) - 1) / 2 + 1) ^ 3 - ((y : ℚ) / 2) ^ 2
        = (((a : ℚ) ^ 3 + 3 * a) - (y : ℚ) ^ 2) / 4 := by ring
    constructor
    · intro h
      have : ((y : ℚ)) ^ 2 = (a : ℚ) ^ 3 + 3 * a := by exact_mod_cast h
      linarith
    · intro h
      have : ((y : ℚ)) ^ 2 = (a : ℚ) ^ 3 + 3 * a := by linarith
      exact_mod_cast this
  · decide
