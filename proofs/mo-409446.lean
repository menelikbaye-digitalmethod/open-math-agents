import OMAStatements.S_mo_409446
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_409446.main := by
  intro μ _ f hf hi hfi
  let m := ∫ x : ℝ, x ∂μ
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hr (x : ℝ) : (∫ t in m..x, deriv f t - deriv f m) = f x - f m - deriv f m * (x - m) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable m x) (continuous_const.intervalIntegrable m x),
      intervalIntegral.integral_deriv_eq_sub (fun t _ => hd t) (hc.intervalIntegrable m x), intervalIntegral.integral_const]
    simp [smul_eq_mul, mul_comm]
  have hlin : Integrable (fun x => deriv f m * (x - m)) μ := (hi.sub (integrable_const m)).const_mul _
  have hsub : Integrable (fun x => f x - f m) μ := hfi.sub (integrable_const _)
  have he : (∫ x, f x ∂μ) - f m = ∫ x, f x - f m - deriv f m * (x - m) ∂μ := by
    rw [integral_sub hsub hlin, integral_sub hfi (integrable_const (f m)), integral_const_mul, integral_sub hi (integrable_const m)]
    simp [m]
  change Integrable (fun x => ∫ t in m..x, deriv f t - deriv f m) μ ∧ (∫ x, f x ∂μ) - f m = (∫ x, (∫ t in m..x, deriv f t - deriv f m) ∂μ) ∧ |(∫ x, f x ∂μ) - f m| ≤ ∫ x, |(∫ t in m..x, deriv f t - deriv f m)| ∂μ
  simp_rw [hr]
  refine ⟨hsub.sub hlin, he, ?_⟩
  rw [he]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun x => f x - f m - deriv f m * (x - m))
