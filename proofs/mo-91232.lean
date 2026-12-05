import OMAStatements.S_mo_91232
import Mathlib

open OMA.S_mo_91232

theorem OMA.solution : type_of% @OMA.S_mo_91232.main := by
  intro n x y hxy
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  induction n with
  | zero =>
    have e1 : hermiteH 1 x = 2 * x := rfl
    have e2 : hermiteH 1 y = 2 * y := rfl
    have e3 : hermiteH 0 x = 1 := rfl
    have e4 : hermiteH 0 y = 1 := rfl
    rw [Finset.sum_range_one, e1, e2, e3, e4]
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : hermiteH (n + 1 + 1) x = 2 * x * hermiteH (n + 1) x - 2 * ((n : ℝ) + 1) * hermiteH n x := rfl
    have e2 : hermiteH (n + 1 + 1) y = 2 * y * hermiteH (n + 1) y - 2 * ((n : ℝ) + 1) * hermiteH n y := rfl
    rw [e1, e2, Nat.factorial_succ]
    push_cast
    have hf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
