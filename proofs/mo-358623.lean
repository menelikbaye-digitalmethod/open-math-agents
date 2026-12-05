import OMAStatements.S_mo_358623
import Mathlib

open OMA.S_mo_358623

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358623.main) := by
  rintro ⟨f, h⟩
  have h₁ := h 1 1 0 (-1)
  have h₂ := h 2 1 0 (-1)
  simp [mode] at h₁ h₂
  rw [h₁] at h₂
  have e := congrFun h₂ (1 : Fock)
  have c := congrArg (MvPolynomial.eval (fun _ : ℕ+ => (1 : ℂ))) e
  norm_num [MvPolynomial.smul_eq_C_mul] at c
