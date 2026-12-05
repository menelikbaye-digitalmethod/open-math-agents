import OMAStatements.S_mo_264059

open OMA.S_mo_264059

open MeasureTheory Real

theorem OMA.solution : type_of% @OMA.S_mo_264059.main := by
  rintro ⟨μ, hμ, transform⟩
  let F (z : ℝ × ℝ) := 2 * sin (π/2*z.1) * cos (π*z.2)
  let G (z : ℝ × ℝ) := cos (π/2*z.1) * sin (π*z.2)
  let D (z : ℝ × ℝ) := π * cos (π/2*z.1) * cos (π*z.2)
  have hx : dx F = D := by
    funext z
    have h := (((hasDerivAt_const_mul (x := z.1) (π/2)).sin).const_mul 2).mul_const
      (cos (π*z.2))
    convert h.deriv using 1 <;> dsimp [dx, F, D] <;> ring
  have hy : dy G = D := by
    funext z
    have h := ((hasDerivAt_const_mul (x := z.2) π).sin).const_mul (cos (π/2*z.1))
    convert h.deriv using 1 <;> dsimp [dy, G, D] <;> ring
  have intD : Integrable D μ := by
    apply Integrable.of_bound (C := π) (by dsimp [D]; fun_prop)
    apply ae_of_all
    intro z
    simp only [D, Real.norm_eq_abs, abs_mul, abs_of_pos pi_pos]
    nlinarith [abs_cos_le_one (π/2*z.1), abs_cos_le_one (π*z.2),
      mul_le_mul_of_nonneg_left (abs_cos_le_one (π*z.2))
        (mul_nonneg pi_pos.le (abs_nonneg (cos (π/2*z.1)))),
      mul_le_mul_of_nonneg_left (abs_cos_le_one (π/2*z.1)) pi_pos.le]
  have hF := (transform F (by dsimp [F]; fun_prop)).1
  have hG := (transform G (by dsimp [G]; fun_prop)).2
  rw [hx] at hF
  rw [hy] at hG
  have impossible := (hF intD).trans (hG intD).symm
  norm_num [signMean, F, G, sin_neg, cos_neg] at impossible
