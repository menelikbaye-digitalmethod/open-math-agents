import OMAStatements.S_mo_328613
import Mathlib

open Set Filter Topology Complex
open OMA.S_mo_328613

theorem OMA.solution : type_of% @OMA.S_mo_328613.main := by
  rintro ⟨r,f,g,A,B,hr,hf,hg,h⟩
  let R := r/2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRr : R < r := by dsimp [R]; linarith
  have hd (z w : ℂ) (hz : ‖z‖ < r) (hw : ‖w‖ < r) (hz' : z ≠ 0) (hw' : w ≠ 0) :
      z^2 * A (z,w) - z^2 * B (z,w) = -w⁻¹ := by
    obtain ⟨_,hn,_,df⟩ := hf (z,w) ⟨hz,hw,hz'⟩
    obtain ⟨_,_,_,dg⟩ := hg (z,w) ⟨hz,hw,hw'⟩
    have de := (((hasDerivAt_id z).mul_const w).inv (mul_ne_zero hz' hw')).cexp.mul dg
    have eqn : (fun t : ℂ => Complex.exp ((t*w)⁻¹) * g (t,w)) =ᶠ[𝓝 z] fun t => f (t,w) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz, isOpen_ne.mem_nhds hz'] with t ht ht'
      simpa [one_div] using (h t w ht hw ht' hw').symm
    have e := (de.congr_of_eventuallyEq eqn.symm).unique df
    simp at e
    rw [h z w hz hw hz' hw'] at e hn
    simp only [one_div] at e hn
    field_simp [hz',hw'] at e ⊢
    grind [Complex.exp_ne_zero]
  let S := Metric.closedBall (0 : ℂ) R ×ˢ Metric.sphere (0 : ℂ) R
  have hc : ContinuousOn B S := by
    intro p hp
    have hz : ‖p.1‖ ≤ R := by simpa using hp.1
    have hw : ‖p.2‖ = R := by simpa using hp.2
    exact (hg p ⟨hz.trans_lt hRr,hw.trans_lt hRr,by intro e; simp [e] at hw; linarith⟩).2.2.1.continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_sphere (0 : ℂ) R)).exists_bound_of_continuousOn hc
  have hi (z : ℂ) (hz : ‖z‖ ≤ R) (hz' : z ≠ 0) :
      ‖2 * (Real.pi : ℂ) * I‖ ≤ 2 * Real.pi * R * (‖z‖^2 * M) := by
    have ha (w : ℂ) (hw : ‖w‖ ≤ R) : DifferentiableAt ℂ (fun w => z^2*A (z,w)) w := by
      apply DifferentiableAt.const_mul
      exact (hf (z,w) ⟨hz.trans_lt hRr, hw.trans_lt hRr,hz'⟩).2.2.1.differentiableAt.comp w (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => (z,t)) w)
    have hzero := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (c := 0) (f := fun w => z^2*A (z,w)) hR.le Set.countable_empty (fun w hw => (ha w (by simpa using hw)).continuousAt.continuousWithinAt) (fun w hw => ha w (by simpa using (Metric.ball_subset_closedBall hw.1)))
    have hone := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable (c := 0) (f := fun _ : ℂ => (1 : ℂ)) hR Set.countable_empty continuousOn_const (fun _ _ => differentiableAt_const _)
    simp at hone
    have he := circleIntegral.integral_congr (c := (0 : ℂ)) (f := fun w => z^2*B (z,w)) (g := fun w => z^2*A (z,w) + w⁻¹) hR.le (by
      intro w hw
      have hwR : ‖w‖ = R := by simpa using hw
      have := hd z w (hz.trans_lt hRr) (hwR.trans_lt hRr) hz' (by intro e; simp [e] at hwR; linarith)
      linear_combination -this)
    rw [circleIntegral.integral_add, hzero, zero_add, hone] at he
    · rw [← he]
      apply circleIntegral.norm_integral_le_of_norm_le_const hR.le
      intro w hw
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (hM (z,w) ⟨by simpa using hz,hw⟩) (sq_nonneg _)
    · apply ContinuousOn.circleIntegrable hR.le
      intro w hw
      exact (ha w (by simpa using (Metric.sphere_subset_closedBall hw))).continuousAt.continuousWithinAt
    · apply ContinuousOn.circleIntegrable hR.le
      intro w hw
      apply ContinuousAt.continuousWithinAt
      apply continuousAt_inv₀
      intro e
      simp [e, hR.ne',hR.ne] at hw
  have hlim : Tendsto (fun t : ℝ => 2 * Real.pi * R * (‖(t : ℂ)‖^2 * M)) (𝓝[>] 0) (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    convert (by fun_prop : ContinuousAt (fun t : ℝ => 2 * Real.pi * R * (‖(t : ℂ)‖^2 * M)) 0).tendsto using 1
    simp
  have hh : ‖2 * (Real.pi : ℂ) * I‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hR)] with t ht htR
    have ht' : 0 < t := ht
    exact hi t (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht'] using htR.le) (by exact_mod_cast ne_of_gt ht'))
  exact (norm_pos_iff.mpr (by simp [Real.pi_ne_zero] : (2 * (Real.pi : ℂ) * I) ≠ 0)).not_ge hh
