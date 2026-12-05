import OMAStatements.S_mo_158509
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158509.main) := by
  rintro ⟨-, h⟩
  have hs : Function.Surjective (![0, 0, 1, 1, 2] : Fin 5 → Fin 3) := by decide
  have := h _ hs
  simp [OMA.S_mo_158509.totalDistance, OMA.S_mo_158509.R, OMA.S_mo_158509.S₂,
    Fin.sum_univ_five, Matrix.cons_val] at this
  norm_num at this
