import OMAStatements.S_mo_130276
import Mathlib
open Set MeasureTheory OMA.S_mo_130276

private lemma ends {f : ℝ → ℝ} (hf : Test 1 f) : f 0 = 0 ∧ f 1 = 0 := by
  constructor <;> by_contra h
  · have := hf.2.2 (subset_tsupport f (show 0 ∈ Function.support f from h))
    exact lt_irrefl _ this.1
  · have := hf.2.2 (subset_tsupport f (show 1 ∈ Function.support f from h))
    exact lt_irrefl _ this.2

private lemma oneGraph : InGraph 1 (fun _ => 1) (fun _ => 0) := by
  refine ⟨memLp_const _, memLp_const _, ?_⟩
  intro φ h
  have hc := h.1.continuous_deriv (by simp)
  have hd := h.1.differentiable (by simp)
  simp [intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable 0 1), (ends h).1, (ends h).2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130276.main) := by
  intro density
  obtain ⟨f,h,small⟩ := density 1 zero_lt_one _ _ oneGraph (1/4) (by norm_num)
  have hc := h.1.continuous
  have hc' := h.1.continuous_deriv (by simp)
  have hd := h.1.differentiable (by simp)
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (fun x _ => hasDerivAt_id x) (fun x _ => (hd x).hasDerivAt) (continuous_const.intervalIntegrable 0 1) (hc'.intervalIntegrable 0 1)
  simp [(ends h).1, (ends h).2] at ibp
  let E := fun x : ℝ => (f x - 1)^2 + (deriv f x)^2
  have he : Continuous E := ((hc.sub continuous_const).pow 2).add (hc'.pow 2)
  have hs : (∫ x in (0:ℝ)..1, E x) < 1/4 := by simpa [E] using small
  have hm : (∫ x in (0:ℝ)..1, 1 - f x - x * deriv f x) ≤ (∫ x in (0:ℝ)..1, 2 * E x + 1/4) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (((continuous_const.sub hc).sub (continuous_id.mul hc')).intervalIntegrable _ _) (((continuous_const.mul he).add continuous_const).intervalIntegrable _ _)
    intro x hx
    dsimp [E]
    nlinarith [sq_nonneg (2*(f x-1)+1/2), sq_nonneg (2*deriv f x+x/2), mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ 1+x)]
  have hi1 : IntervalIntegrable (fun x => 1 - f x) volume 0 1 := (continuous_const.sub hc).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => x * deriv f x) volume 0 1 := (continuous_id.mul hc').intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun x => 2 * E x) volume 0 1 := (continuous_const.mul he).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)/4) volume 0 1 := continuous_const.intervalIntegrable _ _
  have hi5 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_sub hi5 (hc.intervalIntegrable _ _), intervalIntegral.integral_add hi3 hi4, intervalIntegral.integral_const_mul] at hm
  simp at hm
  linarith
