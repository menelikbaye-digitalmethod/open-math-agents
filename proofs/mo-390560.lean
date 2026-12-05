import OMAStatements.S_mo_390560
import Mathlib
open MeasureTheory OMA.S_mo_390560
open scoped ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_390560.main := by
  intro H _ _ _ e l hl _ _ a v
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  rw [Integrable, and_iff_right (by fun_prop), HasFiniteIntegral]
  simp only [scalarSpectral, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]
  let f := fun i => l i ^ (2 * a) * ‖e.repr v i‖ ^ 2
  have hf (i) : 0 ≤ f i := mul_nonneg (Real.rpow_nonneg (hl i).le _) (sq_nonneg _)
  have he (i) : ENNReal.ofReal (‖e.repr v i‖ ^ 2) * ‖‖(l i ^ 2) ^ (a / 2)‖ ^ 2‖ₑ = ENNReal.ofReal (f i) := by
    have h : ((l i ^ 2) ^ (a / 2) : ℝ) = l i ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hl i).le]
      congr 1
      push_cast
      ring
    rw [h, Real.norm_of_nonneg (Real.rpow_nonneg (hl i).le _), Real.enorm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    unfold f
    rw [mul_comm (2 : ℝ) a, Real.rpow_mul (hl i).le, Real.rpow_two, mul_comm]
  simp only [he, lt_top_iff_ne_top]
  constructor
  · intro h
    simpa only [ENNReal.toReal_ofReal (hf _)] using ENNReal.summable_toReal h
  · intro h
    rw [← ENNReal.ofReal_tsum_of_nonneg hf h]
    exact ENNReal.ofReal_ne_top
