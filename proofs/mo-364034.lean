import OMAStatements.S_mo_364034
import Mathlib

open OMA.S_mo_364034

theorem s1_expand (O v P : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) (a : ℝ) :
    dist P (O + a • v) ^ 2 = ‖P - O‖ ^ 2 - 2 * (a * @inner ℝ _ _ (P - O) v) + a ^ 2 := by
  rw [dist_eq_norm, show P - (O + a • v) = (P - O) - a • v by abel, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]

theorem OMA.solution : type_of% @OMA.S_mo_364034.main := by
  intro O v P a b c hv
  rw [s1_expand O v P hv a, s1_expand O v P hv b, s1_expand O v P hv c]
  ring
