import OMAStatements.S_mo_364984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364984.main := by
  intro x y z
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hy : y = 13 * z := by linarith
    have hx : x = 33 * z := by linarith
    exact ⟨z, hx, hy, rfl⟩
  · rintro ⟨t, hx, hy, hz⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
