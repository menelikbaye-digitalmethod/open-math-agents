import OMAStatements.S_mo_374994
import Mathlib
open OMA.S_mo_374994 Real
private theorem push (q w : V) (h : cos (q 1) ≠ 0) : tangent q (rates q w) = rot q * hat w := by
  have h0 := sin_sq_add_cos_sq (q 0)
  have h1 := sin_sq_add_cos_sq (q 1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tangent, rot, rates, X,Y,Z,hat,Matrix.mul_apply,Fin.sum_univ_succ, tan_eq_sin_div_cos] <;> field_simp <;> grind

theorem OMA.solution : type_of% @OMA.S_mo_374994.main := by
  intro Q q p w h k e
  rw [push q w h, push p w k, e, Matrix.mul_assoc]
