import OMAStatements.S_mo_232727
import Mathlib

open OMA.S_mo_232727

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232727.main) := by
  rintro ⟨f, g, h⟩
  have h₁ := congrArg (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) (h 1 1)
  have h₂ := congrArg (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) (h 1 2)
  norm_num [coeffs] at h₁ h₂
  linarith
