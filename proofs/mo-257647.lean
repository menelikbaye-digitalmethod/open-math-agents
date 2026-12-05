import OMAStatements.S_mo_257647
import Mathlib

open OMA.S_mo_257647

theorem OMA.solution : type_of% @OMA.S_mo_257647.main := by
  intro x
  exact ⟨Real.hasSum_cos x, Real.abs_cos_le_one x⟩
