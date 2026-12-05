import OMAStatements.S_oeis_a047211
import Mathlib
open OMA.S_oeis_a047211

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a047211.main) := by
  intro h
  have hp : (M 1).charpoly = Polynomial.X - Polynomial.C (1 : ℚ) := by
    rw [Matrix.charpoly, Matrix.det_eq_elem_of_subsingleton _ 0, Matrix.charmatrix_apply_eq]
    simp [M]
  have hi := hp.symm ▸ Polynomial.irreducible_X_sub_C 1
  grind
