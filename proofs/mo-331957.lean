import OMAStatements.S_mo_331957
import Mathlib

open OMA.S_mo_331957

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331957.main) := by
  intro h
  have hx : Real.sqrt (1 - dot ((3/5:ℝ),0) ((3/5:ℝ),0)) = 4/5 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num [dot]
  have hy : Real.sqrt (1 - dot ((2/3:ℝ),2/15) ((2/3:ℝ),2/15)) = 11/15 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num [dot]
  have h' := h ((3/5:ℝ),0) ((2/3:ℝ),2/15) 1 1 (by norm_num [dot]) (by norm_num [dot]) (by norm_num [cross]) (by norm_num) (by norm_num)
  simp only [OMA.S_mo_331957.midpoint, hx, hy] at h'
  norm_num [sinSq, dot, sub, cross] at h'

