import OMAStatements.S_mo_154650
import Mathlib

open OMA.S_mo_154650

theorem OMA.solution : type_of% @OMA.S_mo_154650.main := by
  intro p hp
  refine ⟨![-p 2, p 3, p 0, -p 1], ![-p 3, -p 2, p 1, p 0], ?_, ?_, ?_⟩
  · simp [tangent] <;> ring
  · simp [tangent] <;> ring
  · simp [omega, lift] <;> nlinarith
