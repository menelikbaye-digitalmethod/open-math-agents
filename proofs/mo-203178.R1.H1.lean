import OMAReductions.R_mo_203178_R1
open OMA.S_mo_203178 MeasureTheory

theorem OMA.solution : OMA.R_mo_203178_R1.H1 := by
  refine ⟨3, by norm_num, ?_⟩
  intro a ha u hu
  have hcu := hu.continuous
  have hdu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hcdu : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
  let F := fun t : ℝ => (2*t-1)*(u t)^2
  let G := fun t : ℝ => 2*(u t)^2 + (2*t-1)*(2*u t * deriv u t)
  have dF (t : ℝ) : HasDerivAt F (G t) t := by
    have h := ((((hasDerivAt_id t).const_mul 2).sub_const 1).mul ((hdu t).hasDerivAt.pow 2))
    simpa [F,G,Pi.mul_def,Pi.pow_def] using h
  have hG : Continuous G := by dsimp [G]; fun_prop
  have eqn : (∫ t in (0:ℝ)..1, G t) = (u 1)^2+(u 0)^2 := by
    rw [intervalIntegral.integral_deriv_eq_sub' F (funext fun t => (dF t).deriv)
      (fun t _ => (dF t).differentiableAt) hG.continuousOn]
    dsimp [F]; ring
  unfold ends bulk
  rw [add_comm ((u 1)^2) ((u 0)^2)] at eqn
  rw [← eqn, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_const.mul hG).intervalIntegrable _ _)
  · apply Continuous.intervalIntegrable; fun_prop
  · intro t ht
    have k : (2*t-1)^2 ≤ 1 := by
      have h := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
      nlinarith
    have hsq := sq_nonneg (deriv u t -(2*t-1)*(a*u t))
    have hg := mul_nonneg (sub_nonneg.mpr k) (sq_nonneg (a*u t))
    have ha' := mul_nonneg (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ a-1)) (sq_nonneg (u t))
    dsimp [G]
    nlinarith [sq_nonneg (deriv u t)]
