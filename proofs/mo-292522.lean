import OMAStatements.S_mo_292522
import Mathlib

open scoped LinearAlgebra.Projectivization

theorem OMA.solution : type_of% @OMA.S_mo_292522.main := by
  rintro ⟨n, f, hf⟩
  letI : Finite ℤ := Finite.of_injective f hf
  exact not_finite ℤ
