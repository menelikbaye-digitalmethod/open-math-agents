import OMAStatements.S_mo_360289
import Mathlib

open OMA.S_mo_360289 in
theorem OMA.solution : type_of% @OMA.S_mo_360289.main := by
  intro lam h1 h2 l hl
  clear hl
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.det_mul, ih]
    congr 1
    simp [Amat, Matrix.det_fin_two]
