import OMAStatements.S_mo_98330
import Mathlib

open OMA.S_mo_98330 in
theorem OMA.solution : type_of% @OMA.S_mo_98330.main := by
  refine ⟨{2, 4, 11, 15}, {6, 8, 13, 17}, rfl, rfl, by decide, by decide, by decide, ?_, by decide⟩
  intro k h1 h4
  interval_cases k <;> decide
