import OMAStatements.S_mo_344268
import Mathlib

open OMA.S_mo_344268

theorem OMA.solution : type_of% @OMA.S_mo_344268.main := by
  intro z₁ z₂ z hz1 hz2 _ _ _ hz
  set c := max (‖1 - z₁‖ / (1 - ‖z₁‖)) (‖1 - z₂‖ / (1 - ‖z₂‖))
  have hc0 : 0 ≤ c := le_max_of_le_left (div_nonneg (norm_nonneg _) (by linarith))
  have N (a b : ℝ) (u v : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hS : Convex ℝ {w : ℂ | ‖1 - w‖ + c * ‖w‖ ≤ c} := by
    intro x hx y hy a b ha hb hab
    have e : (1 : ℂ) - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [Complex.real_smul]
      linear_combination (-1 : ℂ) * (by exact_mod_cast hab : (a : ℂ) + b = 1)
    simp only [Set.mem_setOf_eq, e] at hx hy ⊢
    nlinarith [N a b (1 - x) (1 - y) ha hb, mul_le_mul_of_nonneg_left (N a b x y ha hb) hc0,
      mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have k (w : ℂ) (hw : ‖w‖ < 1) (h : ‖1 - w‖ / (1 - ‖w‖) ≤ c) : ‖1 - w‖ + c * ‖w‖ ≤ c := by
    rw [div_le_iff₀ (by linarith)] at h
    nlinarith
  have hz' : ‖1 - z‖ + c * ‖z‖ ≤ c := convexHull_min (by
    rintro w (rfl | rfl | rfl)
    exacts [k _ hz1 (le_max_left _ _), k _ hz2 (le_max_right _ _), by simp]) hS hz
  rcases lt_or_ge ‖z‖ 1 with h | h
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · have : ‖1 - z‖ = 0 := by nlinarith [norm_nonneg (1 - z), mul_nonneg hc0 (sub_nonneg.2 h)]
    rw [← sub_eq_zero.1 (norm_eq_zero.1 this)]
    simpa using hc0
