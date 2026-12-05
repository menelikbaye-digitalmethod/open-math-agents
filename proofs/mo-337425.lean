import OMAStatements.S_mo_337425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  have hs : ∫ x in -Real.pi..Real.pi, Real.sin x ^ 2 = Real.pi := by
    rw [integral_sin_sq]
    simp
  refine ⟨?_, ?_⟩
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, hs]
    ring
  · nlinarith [Real.pi_gt_three]
