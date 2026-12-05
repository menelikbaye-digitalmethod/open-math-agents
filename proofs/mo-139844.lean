import OMAStatements.S_mo_139844

open MeasureTheory Filter OMA.S_mo_139844
open scoped Topology FourierTransform

private theorem sinc_decay : Tendsto Real.sinc atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun x : ℝ => 1 / x) (Eventually.of_forall fun x => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.sinc_of_ne_zero hx.ne', Real.norm_eq_abs, abs_div, abs_of_pos hx]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) hx.le
  · simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))

private theorem normMultiplier {n : ℕ} (T : ℝ) (ξ : Space n) :
    ‖meanMultiplier T ξ‖ = |Real.sinc (2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * T)| := by
  simp only [meanMultiplier, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem OMA.solution : type_of% @OMA.S_mo_139844.main := by
  intro n hn f
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let F : Lp (α := Space n) ℂ 2 := 𝓕 f
  let g (T : ℝ) (ξ : Space n) := ‖meanMultiplier T ξ * F ξ‖ ^ 2
  have cont (T : ℝ) : Continuous (meanMultiplier (n := n) T) := by
    unfold meanMultiplier
    fun_prop
  have bound : Integrable (fun ξ => ‖F ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have result := tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (F := g) (f := fun _ : Space n => (0 : ℝ)) (fun ξ => ‖F ξ‖ ^ 2)
    (Eventually.of_forall fun T => (((cont T).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable F)).norm.pow 2))
    (Eventually.of_forall fun T => Eventually.of_forall fun ξ => by
      dsimp [g]
      rw [abs_of_nonneg (sq_nonneg _), norm_mul, normMultiplier]
      apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sinc_le_one _))
    bound (by
      filter_upwards [(volume : Measure (Space n)).ae_ne 0] with ξ hξ
      have hc : 0 < 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
      have h := sinc_decay.comp ((tendsto_const_mul_atTop_of_pos hc).2 tendsto_id)
      have hh := (h.abs.mul_const ‖F ξ‖).pow 2
      simpa [g, norm_mul, normMultiplier] using hh)
  simpa [meanNormSq, g, F] using result
