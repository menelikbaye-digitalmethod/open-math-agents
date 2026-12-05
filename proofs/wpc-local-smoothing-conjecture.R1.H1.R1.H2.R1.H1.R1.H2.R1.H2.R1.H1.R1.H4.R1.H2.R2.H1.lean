import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2

open MeasureTheory

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2.H1 := by
  rintro U f δ γ x₀ q M hγ hU hq hlow hx ⟨F, hsmooth, hgood, hmajor, hupper⟩
  refine ⟨F, ⟨hsmooth, hgood⟩, ?_, (hupper x₀).trans (add_le_add_left hx _)⟩
  have hcomp : Continuous (F ∘ γ) := hsmooth.continuousOn.comp_continuous hγ hU
  have hinner :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t θ => F (γ (t, θ))) (μ := volume) hcomp 0 (2 * Real.pi)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_const.mul hq).intervalIntegrable _ _) (hinner.intervalIntegrable _ _)
  intro t ht
  have bound := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ => q t)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (continuous_const.intervalIntegrable _ _)
    ((hcomp.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (fun θ _ => (hlow t ht θ).trans (hmajor _ (hU (t, θ))))
  simpa [Pi.mul_apply, Function.comp_apply, smul_eq_mul] using bound
