import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2

-- Credit: @Oceanswave

/-!
# Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H1.R2.H1`

Given `c > 0`, `d : ℕ`, `w : ℂ`, and `L : ℂ → ℂ` satisfying the local completed functional
equation on `𝓝[≠] 1`, define
`u z := w * (c : ℂ) ^ (2 - 2 * z) * (Complex.Gamma z / Complex.Gamma (2 - z)) ^ d`:
1. Since `(c : ℂ) ≠ 0`, `Complex.Gamma` is differentiable at `1`, and `Complex.Gamma 1 = 1 ≠ 0`,
   `u` is continuous at `1` and evaluates to `u 1 = w * c ^ 0 * (1 / 1) ^ d = w`.
2. Since `Complex.Gamma (2 - z) ≠ 0` on a neighborhood of `1` and `(c : ℂ) ^ (-(2 - z)) ≠ 0`,
   canceling `(c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ d` from the completed functional
   equation gives `L (2 - z) = u z * L z` on `𝓝[≠] 1`.
-/

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2.H1 := by
  intro c d w L hc hfe
  let u : ℂ → ℂ := fun z =>
    w * (c : ℂ) ^ (2 - 2 * z) * (Complex.Gamma z / Complex.Gamma (2 - z)) ^ d
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h2sub : ContinuousAt (fun z : ℂ => (2 : ℂ) - z) 1 :=
    continuousAt_const.sub continuousAt_id
  have h2sub1 : (2 : ℂ) - 1 = 1 := by norm_num
  have hgam1 : ContinuousAt Complex.Gamma 1 := Complex.differentiableAt_Gamma_one.continuousAt
  have hgam2 : ContinuousAt (fun z : ℂ => Complex.Gamma (2 - z)) 1 :=
    (h2sub1.symm ▸ hgam1 : ContinuousAt Complex.Gamma ((2 : ℂ) - 1)).comp h2sub
  have hgam2_ne : Complex.Gamma ((2 : ℂ) - 1) ≠ 0 := by
    rw [h2sub1, Complex.Gamma_one]
    exact one_ne_zero
  have hpow : ContinuousAt (fun z : ℂ => (c : ℂ) ^ (2 - 2 * z)) 1 := by
    have heq : (fun z : ℂ => (c : ℂ) ^ (2 - 2 * z)) =
        fun z : ℂ => Complex.exp (Complex.log (c : ℂ) * (2 - 2 * z)) :=
      funext fun z => Complex.cpow_def_of_ne_zero hc0 _
    rw [heq]
    exact Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
  have hu_cont : ContinuousAt u 1 :=
    (continuousAt_const.mul hpow).mul ((hgam1.div hgam2 hgam2_ne).pow d)
  have hu1 : u 1 = w := by
    dsimp only [u]
    rw [show (2 : ℂ) - 2 * 1 = 0 by norm_num, Complex.cpow_zero, h2sub1, Complex.Gamma_one,
      div_one, one_pow, mul_one, mul_one]
  refine ⟨u, hu_cont, hu1, ?_⟩
  have hev_gam : ∀ᶠ z : ℂ in nhds (1 : ℂ), Complex.Gamma (2 - z) ≠ 0 :=
    hgam2.tendsto.eventually_ne hgam2_ne
  filter_upwards [hfe, hev_gam.filter_mono nhdsWithin_le_nhds] with z hfz hgz
  have hcp_ne : (c : ℂ) ^ (-(2 - z)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hc0)
  have hgd_ne : Complex.Gamma (2 - z) ^ d ≠ 0 := pow_ne_zero d hgz
  apply mul_left_cancel₀ (mul_ne_zero hcp_ne hgd_ne)
  rw [hfz]
  dsimp only [u]
  have hcp_mul : (c : ℂ) ^ (-(2 - z)) * (c : ℂ) ^ (2 - 2 * z) = (c : ℂ) ^ (-z) := by
    rw [← Complex.cpow_add _ _ hc0]
    congr 1
    ring
  have hgam_mul : Complex.Gamma (2 - z) ^ d * (Complex.Gamma z / Complex.Gamma (2 - z)) ^ d =
      Complex.Gamma z ^ d := by
    rw [← mul_pow, mul_div_cancel₀ _ hgz]
  calc w * ((c : ℂ) ^ (-z) * Complex.Gamma z ^ d * L z)
      = w * (((c : ℂ) ^ (-(2 - z)) * (c : ℂ) ^ (2 - 2 * z)) *
          (Complex.Gamma (2 - z) ^ d * (Complex.Gamma z / Complex.Gamma (2 - z)) ^ d) * L z) := by
        rw [hcp_mul, hgam_mul]
    _ = (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ d *
          (w * (c : ℂ) ^ (2 - 2 * z) * (Complex.Gamma z / Complex.Gamma (2 - z)) ^ d * L z) := by
        ring
