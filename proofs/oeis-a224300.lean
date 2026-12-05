import OMAStatements.S_oeis_a224300
import Mathlib

open OMA.S_oeis_a224300

theorem OMA.solution : type_of% @OMA.S_oeis_a224300.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [collatzRat]
