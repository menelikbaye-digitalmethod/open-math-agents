import OMAStatements.S_mo_328267
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_328267.main := by
  intro n hn G H dG dH C df hg hk hcompat hdf
  have h1 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hg
  have h2 : (G + H)⁻¹ * (G + H) = 1 := Matrix.nonsing_inv_mul _ hk
  have he : dG + dH = (G + H) * C + (dH - H * C) := by rw [hcompat, Matrix.add_mul]; abel
  rw [hdf, he, Matrix.mul_add, Matrix.trace_add, hcompat, ← Matrix.mul_assoc, h2, Matrix.one_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  abel
