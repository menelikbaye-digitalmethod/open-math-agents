import OMAStatements.S_mo_84843
import Mathlib

open OMA.S_mo_84843

private def tuple : Fin 4 → Equiv.Perm (Fin 4) :=
  ![finRotate 4, (finRotate 4)^2, (finRotate 4)^2, (finRotate 4)⁻¹]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84843.main) := by
  intro h
  have bad := h 4 (by decide) tuple (by decide) (by decide) (by unfold connected; decide) 2 (by decide)
  contradiction
