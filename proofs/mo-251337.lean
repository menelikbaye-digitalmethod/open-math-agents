import OMAStatements.S_mo_251337
import Mathlib
open OMA.S_mo_251337

theorem OMA.solution : type_of% @OMA.S_mo_251337.main := by
  intro n _ hn x
  have h : (n : ℝ) - 4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  unfold qNew paneitz
  rw [← Real.exp_mul]
  rw [mul_assoc, ← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add]
  have he : (((n : ℝ)-4)/2*x.w)*(-((n : ℝ)+4)/((n : ℝ)-4)) +
      ((n : ℝ)-4)/2*x.w = -4*x.w := by
    field_simp
    <;> ring
  rw [he, ← mul_assoc, mul_comm (2 / ((n : ℝ) - 4)) (Real.exp _), mul_assoc]
  congr 1
  unfold lapTraceNewScaled normNewScaled traceNew qOriginal lapS
  field_simp
  <;> ring
