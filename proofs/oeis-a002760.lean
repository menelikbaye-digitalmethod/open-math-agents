import OMAStatements.S_oeis_a002760

import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002760.main) := fun H =>
  (by decide : (0 : ℕ) ≠ 8) ((H 0).mp ⟨Or.inl ⟨0,rfl⟩, Or.inl ⟨1,rfl⟩⟩)
