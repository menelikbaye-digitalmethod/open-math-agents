import OMAStatements.S_mo_454742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454742.main := by
  intro a b c d x y hac hx1 hx2 hy1 hy2
  have hx : (a - c) * x + (b - d) = 0 := by
    linear_combination hx1 - hx2
  have hy : (a - c) * y + (b - d) = 0 := by
    linear_combination hy1 - hy2
  have hprod : (a - c) * (x - y) = 0 := by
    linear_combination hx - hy
  have hne : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hsub : x - y = 0 := (mul_eq_zero.mp hprod).resolve_left hne
  exact sub_eq_zero.mp hsub
