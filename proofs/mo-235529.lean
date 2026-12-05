import OMAStatements.S_mo_235529
import Mathlib

open OMA.S_mo_235529

theorem OMA.solution : type_of% @OMA.S_mo_235529.main := by
  intro i
  refine ⟨by decide +kernel, by decide +kernel, ⟨2, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
