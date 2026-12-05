import OMAStatements.S_mo_460712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460712.main := by
  intro G _ _ p hp
  have := Fact.mk hp
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  exact ⟨P, P.isPGroup', P.not_dvd_index⟩
