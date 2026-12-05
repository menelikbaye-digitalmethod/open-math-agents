import OMAStatements.S_mo_414436
import Mathlib

open OMA.S_mo_414436

theorem OMA.solution : type_of% @OMA.S_mo_414436.main := by
  intro K _ s a q x ha ha1 _ _ hx
  have hd : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hd' : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  constructor
  · intro f
    simp only [hecke, map_mul, map_inv₀]
    field_simp
    <;> ring
  · intro hq hs hm h
    have hh := h 1
    simp only [mul_one, hecke, map_one, sub_self, zero_div, zero_sub] at hh
    have hden : 1 - a⁻¹ = (a - 1) / a := by field_simp
    rw [hden] at hh
    field_simp at hh
    have hh' : (q - 1) * (s x - x) * (a + 1) = 0 := by linear_combination hh
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hq) (sub_ne_zero.mpr hs)) (by simpa using sub_ne_zero.mpr hm)) hh'
