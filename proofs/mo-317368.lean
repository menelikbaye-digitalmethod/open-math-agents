import OMAStatements.S_mo_317368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317368.main := by
  intro p _ F a h
  obtain ⟨z, h1, h2, -⟩ := hensels_lemma h
  exact ⟨z, h1, h2⟩

