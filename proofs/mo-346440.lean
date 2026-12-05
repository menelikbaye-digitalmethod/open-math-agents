import OMAStatements.S_mo_346440
import Mathlib

namespace MO346440

open OMA.S_mo_346440

theorem disproof : ¬ (type_of% @OMA.S_mo_346440.main) := by
  intro h
  apply h 1 le_rfl
  rw [Matrix.det_unique]
  simp [x]

end MO346440

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346440.main) := MO346440.disproof
