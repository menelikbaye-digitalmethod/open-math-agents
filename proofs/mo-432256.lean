import OMAStatements.S_mo_432256
import Mathlib

open OMA.S_mo_432256

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432256.main) := by
  intro h
  obtain ⟨e⟩ := h ℂ (LinearEquiv.refl ℂ ℂ)
  have hd : diff (LinearEquiv.refl ℂ ℂ) = 0 := by simp [diff]
  rw [hd, LinearMap.range_rangeRestrict, LinearMap.range_zero] at e
  have a := e.finrank_eq
  have b := (⊤ : Submodule ℂ (⊥ : Submodule ℂ ℂ)).finrank_quotient_add_finrank
  have c := (⊥ : Submodule ℂ ℂ).finrank_quotient_add_finrank
  simp at b c
  omega
