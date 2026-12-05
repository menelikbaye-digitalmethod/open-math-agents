import OMAStatements.S_mo_412473
import Mathlib

open OMA.S_mo_412473

theorem OMA.solution : type_of% @OMA.S_mo_412473.main := by
  intro a b l hb hl hal
  dsimp only
  have hb2 : b ^ 2 = (a + l) * (a ^ 2 - a * l + l ^ 2) := by linear_combination hb - hl
  have hx : (b / (a + l)) ^ 2 - a + l = 3 * l ^ 2 / (a + l) - l := by
    rw [div_pow, hb2]; field_simp; ring
  rw [hx]
  have hl4 : l ^ 4 = l := by linear_combination l * hl
  constructor
  · have e1 : (-3 * l ^ 2 * b / (a + l) ^ 2) ^ 2
        = 9 * l ^ 4 * ((a + l) * (a ^ 2 - a * l + l ^ 2)) / (a + l) ^ 4 := by
      rw [← hb2]; field_simp; try ring
    have e2 : (3 * l ^ 2 / (a + l) - l) ^ 3 = l ^ 3 * (3 * l / (a + l) - 1) ^ 3 := by ring
    rw [e1, e2, hl, hl4, one_mul]
    field_simp
    ring
  · field_simp
    ring
