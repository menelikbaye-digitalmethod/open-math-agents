import OMAStatements.S_mo_266451
import Mathlib

open OMA.S_mo_266451

theorem OMA.solution : type_of% @OMA.S_mo_266451.main := by
  intro h
  rcases h with ⟨f, hf⟩
  have h₁ := hf [1] [-1]
  have h₂ := hf [0, 0] [-1]
  have he : cohom [1] = cohom [0, 0] := by decide
  have ht₁ : index (tensorDegrees [1] [-1]) = 1 := by decide
  have ht₂ : index (tensorDegrees [0, 0] [-1]) = 0 := by decide
  rw [he, ht₁] at h₁
  rw [ht₂] at h₂
  omega
