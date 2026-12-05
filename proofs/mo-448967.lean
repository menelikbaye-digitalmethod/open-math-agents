import OMAStatements.S_mo_448967
import Mathlib

open OMA.S_mo_448967 in
theorem OMA.solution : type_of% @OMA.S_mo_448967.main := by
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · interval_cases k <;> decide +kernel
  all_goals decide +kernel
