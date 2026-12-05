import OMAStatements.S_mo_247688
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_247688.main := by
  refine ⟨1, one_pos, fun d => ?_⟩
  set E := EuclideanSpace ℝ (Fin d)
  let K1 : E → ℝ := fun x => Real.smoothTransition (1 - ‖x‖ ^ 2)
  have K1s : ContDiff ℝ (⊤ : ℕ∞) K1 :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have K1c : HasCompactSupport K1 := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) (fun x hx => ?_)
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [norm_nonneg x]
  have K1n : 0 ≤ K1 := fun x => Real.smoothTransition.nonneg _
  have K10 : K1 0 ≠ 0 := by simp [K1]
  have Ipos : 0 < ∫ x, K1 x :=
    K1s.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero K1c K1n K10
  set I := ∫ x, K1 x
  let K0 : E → ℝ := fun x => K1 x / I
  have K0s : ContDiff ℝ (⊤ : ℕ∞) K0 := K1s.div_const _
  set J := ∫ x, ‖fderiv ℝ K0 x‖
  have Jn : 0 ≤ J := integral_nonneg (fun _ => norm_nonneg _)
  set R : ℝ := 1 + J
  have Rpos : 0 < R := by positivity
  let a : ℝ := (R ^ d)⁻¹
  let K : E → ℝ := fun x => a * K0 (R⁻¹ • x)
  have Ks : ContDiff ℝ (⊤ : ℕ∞) K :=
    contDiff_const.mul (K0s.comp (contDiff_const_smul _))
  have Kc : HasCompactSupport K := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) (fun x hx => ?_)
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have h : 1 < ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 Rpos), inv_mul_eq_div, one_lt_div Rpos]
      exact hx
    show a * (K1 (R⁻¹ • x) / I) = 0
    rw [show K1 (R⁻¹ • x) = 0 from Real.smoothTransition.zero_of_nonpos (by nlinarith)]
    simp
  have hfd : ∀ x, fderiv ℝ K x = (a * R⁻¹) • fderiv ℝ K0 (R⁻¹ • x) := by
    intro x
    have h1 : HasFDerivAt (fun y : E => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      (ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul R⁻¹
    have h2 := ((K0s.differentiable (by simp)) (R⁻¹ • x)).hasFDerivAt.comp x h1
    have h3 := h2.const_mul a
    show fderiv ℝ (fun y => a * (K0 ∘ HSMul.hSMul R⁻¹) y) x = _
    rw [h3.fderiv]
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul]
  have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  refine ⟨K, fun t => a * (Real.smoothTransition (1 - (R⁻¹ * t) ^ 2) / I), ?_, Ks, Kc, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [K, K0, K1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 Rpos)]
  · intro x
    exact mul_nonneg (by positivity) (div_nonneg (K1n _) Ipos.le)
  · show ∫ x, a * K0 (R⁻¹ • x) = 1
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume K0 Rpos.le, hdim]
    simp only [K0, integral_div, smul_eq_mul]
    rw [show ∫ a, K1 a = I from rfl]
    simp only [a]
    field_simp
  · exact (Ks.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport (Kc.fderiv (𝕜 := ℝ)).norm
  · simp_rw [hfd, norm_smul]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun y => ‖fderiv ℝ K0 y‖) Rpos.le, hdim]
    simp only [Real.norm_eq_abs, smul_eq_mul, a]
    rw [abs_of_pos (by positivity)]
    have : (R ^ d)⁻¹ * R⁻¹ * (R ^ d * J) = J / R := by field_simp
    rw [this, div_le_one Rpos]
    linarith
