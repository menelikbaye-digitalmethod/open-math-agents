import OMAStatements.S_mo_250669
import Mathlib


open OMA.S_mo_250669

theorem OMA.solution : type_of% @OMA.S_mo_250669.main := by
  refine ⟨2, 1, 0, Real.pi, 1, 1, Real.pi / 3, -Real.pi / 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro h
    have h1 : (2:ℝ) = 1 := by
      simpa using congrArg Prod.fst h
    norm_num at h1
  · intro t
    have h1 : Real.cos (t + 0) = Real.cos t := by simp
    have h2 : Real.cos (t + Real.pi) = - Real.cos t := by
      rw [Real.cos_add, Real.cos_pi, Real.sin_pi]
      ring
    rw [h1, h2]
    ring
  · intro t
    have h1 : Real.cos (t + Real.pi / 3) = Real.cos t * Real.cos (Real.pi / 3) - Real.sin t * Real.sin (Real.pi / 3) := Real.cos_add t (Real.pi / 3)
    have h2 : Real.cos (t + -Real.pi / 3) = Real.cos t * Real.cos (Real.pi / 3) + Real.sin t * Real.sin (Real.pi / 3) := by
      have h : t + -Real.pi / 3 = t - Real.pi / 3 := by ring
      rw [h]
      exact Real.cos_sub t (Real.pi / 3)
    rw [h1, h2, Real.cos_pi_div_three]
    ring
