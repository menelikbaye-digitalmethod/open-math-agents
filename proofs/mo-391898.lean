import OMAStatements.S_mo_391898
import Mathlib

open OMA.S_mo_391898

theorem OMA.solution : type_of% @OMA.S_mo_391898.main := by
  intro A B C D u v k hk hD
  have hk1 : (1 : ℝ) + k ≠ 0 := by positivity
  have key : (A - (k * v) • (C - A)) - (A + (k * u / (1 + k)) • (B - A)) =
      (-k) • (D - (A + (k * u / (1 + k)) • (B - A))) := by
    rw [hD]
    have e2 : k * u - k * (k * u / (1 + k)) - k * u / (1 + k) = 0 := by field_simp; ring
    linear_combination (norm := module) e2 • (B - A)
  refine ⟨_, _, rfl, rfl, key, ?_⟩
  intro hne
  rw [key, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hk]
  exact mul_div_cancel_right₀ k (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
