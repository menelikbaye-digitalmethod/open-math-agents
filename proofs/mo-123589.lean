import OMAStatements.S_mo_123589

namespace GaussianNegativeMoment

open MeasureTheory ProbabilityTheory Set Complex OMA.S_mo_123589

noncomputable def logistic (y : ℝ) : ℝ := Real.exp y / (1 + Real.exp y)

lemma logistic_pos (y : ℝ) : 0 < logistic y := by
  unfold logistic
  positivity

lemma logistic_lt_one (y : ℝ) : logistic y < 1 := by
  unfold logistic
  have h : 0 < 1 + Real.exp y := by positivity
  apply (div_lt_iff₀ h).mpr
  linarith

lemma one_sub_logistic (y : ℝ) : 1 - logistic y = 1 / (1 + Real.exp y) := by
  unfold logistic
  field_simp
  ring

lemma logistic_deriv (y : ℝ) :
    HasDerivAt logistic (logistic y * (1 - logistic y)) y := by
  have hd : (((fun _ : ℝ => (1 : ℝ)) + Real.exp) y) ≠ 0 := by
    change 1 + Real.exp y ≠ 0
    positivity
  have h := (Real.hasDerivAt_exp y).div
    ((hasDerivAt_const y (1 : ℝ)).add (Real.hasDerivAt_exp y)) hd
  apply h.congr_deriv
  change (Real.exp y * (1 + Real.exp y) - Real.exp y * (0 + Real.exp y)) /
    (1 + Real.exp y)^2 = _
  rw [one_sub_logistic]
  unfold logistic
  field_simp
  ring

lemma logistic_injective : Function.Injective logistic := by
  apply StrictMono.injective
  apply strictMono_of_deriv_pos
  intro y
  rw [(logistic_deriv y).deriv]
  exact mul_pos (logistic_pos _) (sub_pos.mpr (logistic_lt_one _))

lemma logistic_range : logistic '' (univ : Set ℝ) = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨y, _, rfl⟩
    exact ⟨logistic_pos _, logistic_lt_one _⟩
  · intro h
    have hd : 0 < 1 - u := sub_pos.mpr h.2
    refine ⟨Real.log (u / (1 - u)), mem_univ _, ?_⟩
    unfold logistic
    rw [Real.exp_log (div_pos h.1 hd)]
    field_simp
    ring

noncomputable def shape (n y : ℝ) : ℝ :=
  Real.exp (n / 2 * y - n * Real.log (1 + Real.exp y))

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, mul_add, Complex.exp_add]

lemma phase_re (x : ℝ) : (phase x).re = Real.cos x := by
  simp [phase, Complex.exp_re]

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

noncomputable def betaPlus (n z : ℝ) : ℂ := (n / 2 : ℝ) + Complex.I * z

noncomputable def betaMinus (n z : ℝ) : ℂ := (n / 2 : ℝ) - Complex.I * z

noncomputable def betaShape (n z u : ℝ) : ℂ :=
  (u : ℂ) ^ (betaPlus n z - 1) * (1 - (u : ℂ)) ^ (betaMinus n z - 1)

lemma beta_shape_change (n z y : ℝ) :
    |logistic y * (1 - logistic y)| • betaShape n z (logistic y) =
      phase (z * y) * (shape n y : ℂ) := by
  have h₁ := logistic_pos y
  have h₂ := sub_pos.mpr (logistic_lt_one y)
  have h₃ : 0 < 1 + Real.exp y := by positivity
  have L₁ : Real.log (logistic y) = y - Real.log (1 + Real.exp y) := by
    unfold logistic
    rw [Real.log_div (Real.exp_pos _).ne' h₃.ne', Real.log_exp]
  have L₂ : Real.log (1 - logistic y) = -Real.log (1 + Real.exp y) := by
    rw [one_sub_logistic, Real.log_div one_ne_zero h₃.ne', Real.log_one, zero_sub]
  have hJ : logistic y * (1 - logistic y) =
      Real.exp (Real.log (logistic y) + Real.log (1 - logistic y)) := by
    rw [Real.exp_add, Real.exp_log h₁, Real.exp_log h₂]
  rw [abs_of_pos (mul_pos h₁ h₂), Complex.real_smul, hJ]
  unfold betaShape phase shape
  rw [show (1 - (logistic y : ℂ)) = ((1 - logistic y : ℝ) : ℂ) by push_cast; rfl]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h₁.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h₂.ne'),
    ← Complex.ofReal_log h₁.le, ← Complex.ofReal_log h₂.le, L₁, L₂]
  push_cast
  simp only [← Complex.exp_add]
  congr 1
  unfold betaPlus betaMinus
  push_cast
  ring

lemma beta_transform (n z : ℝ) (hn : 0 < n) :
    Integrable (fun y => phase (z * y) * (shape n y : ℂ)) ∧
      (∫ y : ℝ, phase (z * y) * (shape n y : ℂ)) = gammaQuot n z := by
  have hp : 0 < (betaPlus n z).re := by simpa [betaPlus] using half_pos hn
  have hm : 0 < (betaMinus n z).re := by simpa [betaMinus] using half_pos hn
  have hsub : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt logistic
      (logistic x * (1 - logistic x)) univ x :=
    fun x _ => (logistic_deriv x).hasDerivWithinAt
  have hint := integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ hsub logistic_injective.injOn (betaShape n z)
  rw [logistic_range] at hint
  have hbeta : IntegrableOn (betaShape n z) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hp hm)
  have h := hint.mp hbeta
  simp only [beta_shape_change, integrableOn_univ] at h
  refine ⟨h, ?_⟩
  have he := integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ hsub logistic_injective.injOn (betaShape n z)
  rw [logistic_range] at he
  simp only [beta_shape_change, Measure.restrict_univ] at he
  rw [← he, ← integral_Ioc_eq_integral_Ioo]
  have hB : Complex.betaIntegral (betaPlus n z) (betaMinus n z) =
      ∫ u in Ioc 0 1, betaShape n z u :=
    intervalIntegral.integral_of_le (by norm_num)
  rw [← hB]
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hp hm]
  have hsum : betaPlus n z + betaMinus n z = (n : ℂ) := by
    unfold betaPlus betaMinus
    push_cast
    ring
  rw [hsum]
  rfl

lemma shape_integrable {n : ℝ} (hn : 0 < n) : Integrable (shape n) := by
  have h := (beta_transform n 0 hn).1.re
  simpa [RCLike.re_eq_complex_re, phase] using h

lemma gamma_real (n z : ℝ) : ((gammaQuot n z).re : ℂ) = gammaQuot n z := by
  have htwo : starRingEnd ℂ (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = (1 : ℂ) + 1 by norm_num, map_add, map_one]
  have h₁ : starRingEnd ℂ (betaPlus n z) = betaMinus n z := by
    simp [betaPlus, betaMinus, sub_eq_add_neg, htwo]
  have h₂ : Gamma (betaMinus n z) = starRingEnd ℂ (Gamma (betaPlus n z)) := by
    rw [← Gamma_conj, h₁]
  have hReal : gammaQuot n z =
      ((Complex.normSq (Gamma (betaPlus n z)) / Real.Gamma n : ℝ) : ℂ) := by
    change Gamma (betaPlus n z) * Gamma (betaMinus n z) / Gamma (n : ℂ) = _
    rw [h₂, Complex.mul_conj, Complex.Gamma_ofReal, Complex.ofReal_div]
  rw [hReal, Complex.ofReal_re]

lemma shifted_cos {n : ℝ} (hn : 0 < n) (a z : ℝ) :
    (∫ y : ℝ, Real.cos ((y + a) * z) * shape n y) =
      Real.cos (a * z) * (gammaQuot n z).re := by
  have heq (y : ℝ) : phase ((y+a)*z) * (shape n y : ℂ) =
      phase (a*z) * (phase (z*y) * (shape n y : ℂ)) := by
    rw [show (y+a)*z = a*z + z*y by ring, phase_add, mul_assoc]
  have h := beta_transform n z hn
  have hint := h.1.const_mul (phase (a*z))
  simp only [← heq] at hint
  have hI : (∫ y : ℝ, phase ((y+a)*z) * (shape n y : ℂ)) =
      phase (a*z) * gammaQuot n z := by
    simp only [heq, MeasureTheory.integral_const_mul, h.2]
  have hr : (∫ y : ℝ, Real.cos ((y+a)*z) * shape n y) =
      (∫ y : ℝ, phase ((y+a)*z) * (shape n y : ℂ)).re := by
    simpa [RCLike.re_eq_complex_re, Complex.mul_re, phase_re] using integral_re hint
  rw [hr, hI, ← gamma_real n z]
  simp [Complex.mul_re, phase_re]

noncomputable def decay (v : NNReal) (z : ℝ) : ℝ := Real.exp (-(v : ℝ) / 2 * z ^ 2)

lemma decay_integrable {v : NNReal} (hv : 0 < v) : Integrable (decay v) := by
  have hb : 0 < (v : ℝ) / 2 := half_pos (by exact_mod_cast hv)
  have hfun : decay v = fun z : ℝ => Real.exp (-((v : ℝ) / 2) * z ^ 2) := by
    funext z
    unfold decay
    congr 1
    ring
  rw [hfun]
  exact integrable_exp_neg_mul_sq hb

lemma gaussian_cos (v : NNReal) (hv : 0 < v) (a : ℝ) :
    (∫ z : ℝ, Real.cos (a * z) * decay v z) = 2 * Real.pi * gaussianPDFReal 0 v a := by
  let B : ℝ := (v : ℝ) / 2
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hb : 0 < B := half_pos hv'
  have hp := Real.pi_pos
  have hF := fourierIntegral_gaussian (b := (B : ℂ)) (by simpa using hb) (a : ℂ)
  have hI : Integrable (fun z : ℝ => phase (a*z) * (decay v z : ℂ)) := by
    apply (decay_integrable hv).mono'
    · apply Continuous.aestronglyMeasurable
      unfold phase decay
      fun_prop
    · exact ae_of_all _ fun z => by
        have hd : 0 < decay v z := Real.exp_pos _
        rw [norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have h₁ (z : ℝ) : Complex.exp (Complex.I * (a : ℂ) * z) = phase (a*z) := by
    simp [phase, mul_assoc]
  have h₂ (z : ℝ) : Complex.exp (-(B : ℂ) * (z : ℂ) ^ 2) = (decay v z : ℂ) := by
    unfold decay B
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp only [h₁, h₂] at hF
  have hpow : ((Real.pi : ℂ) / (B : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / B) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    norm_num
  have hexp : (-(a : ℂ) ^ 2 / (4 * (B : ℂ))) =
      ((-a ^ 2 / (2 * (v : ℝ)) : ℝ) : ℂ) := by
    unfold B
    push_cast
    ring_nf
  rw [hpow, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at hF
  have hr : (∫ z : ℝ, Real.cos (a * z) * decay v z) =
      (∫ z : ℝ, phase (a*z) * (decay v z : ℂ)).re := by
    simpa [RCLike.re_eq_complex_re, Complex.mul_re, phase_re] using integral_re hI
  rw [hr, hF, Complex.ofReal_re, gaussianPDFReal_def]
  have hroot : Real.sqrt (Real.pi / B) * Real.sqrt (2 * Real.pi * (v : ℝ)) = 2 * Real.pi := by
    rw [← Real.sqrt_mul (show 0 ≤ Real.pi / B by positivity)]
    have hf : Real.pi / B * (2 * Real.pi * (v : ℝ)) = (2 * Real.pi) ^ 2 := by
      unfold B
      field_simp [hv'.ne']
    rw [hf, Real.sqrt_sq (by positivity)]
  have hrn : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 := by positivity
  have hroot' := (eq_div_iff hrn).mpr hroot
  rw [hroot']
  simp [sub_zero, div_eq_mul_inv]
  <;> ring

lemma convolution_cos {n : ℝ} (hn : 0 < n) {v : NNReal} (hv : 0 < v) (a : ℝ) :
    (∫ y : ℝ, shape n y * gaussianPDFReal 0 v (y+a)) =
      (1 / (2 * Real.pi)) *
        (∫ z : ℝ, Real.cos (a*z) * decay v z * (gammaQuot n z).re) := by
  let K (y z : ℝ) := shape n y * (Real.cos ((y+a)*z) * decay v z)
  have hint : Integrable (Function.uncurry K) (volume.prod volume) := by
    apply ((shape_integrable hn).mul_prod (decay_integrable hv)).mono'
    · apply Continuous.aestronglyMeasurable
      have hlog : Continuous (fun y : ℝ => Real.log (1 + Real.exp y)) :=
        Continuous.log (by fun_prop) (fun y => by positivity)
      have hshape : Continuous (shape n) := by
        unfold shape
        fun_prop
      unfold Function.uncurry K decay
      fun_prop
    · exact ae_of_all _ fun p => by
        have hsh : 0 ≤ shape n p.1 := (Real.exp_pos _).le
        have hd : 0 ≤ decay v p.2 := (Real.exp_pos _).le
        simp only [Function.uncurry, K, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsh,
          abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_left
          (by simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hd) hsh
  have hleft (y : ℝ) : (∫ z : ℝ, K y z) =
      (2 * Real.pi) * (shape n y * gaussianPDFReal 0 v (y+a)) := by
    unfold K
    rw [MeasureTheory.integral_const_mul, gaussian_cos v hv]
    ring
  have hright (z : ℝ) : (∫ y : ℝ, K y z) =
      Real.cos (a*z) * decay v z * (gammaQuot n z).re := by
    have he (y : ℝ) : K y z = (Real.cos ((y+a)*z) * shape n y) * decay v z := by
      unfold K
      ring
    simp_rw [he, MeasureTheory.integral_mul_const, shifted_cos hn a z]
    ring
  have he := integral_integral_swap hint
  simp only [hleft, hright, MeasureTheory.integral_const_mul] at he
  rw [← he]
  field_simp [Real.pi_ne_zero]

lemma gaussian_tilt (c n : ℝ) (hc : 0 < c) (v : NNReal) (hv : 0 < v) (y : ℝ) :
    gaussianPDFReal 0 v (y + Real.log c) * (c + Real.exp (y + Real.log c)) ^ (-n) =
      (c ^ (-n / 2) * Real.exp ((v : ℝ) * n ^ 2 / 8)) *
        (shape n y * gaussianPDFReal 0 v (y + Real.log c + (v : ℝ) * n / 2)) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have he : 0 < 1 + Real.exp y := by positivity
  have heq : c + Real.exp (y + Real.log c) = c * (1 + Real.exp y) := by
    rw [Real.exp_add, Real.exp_log hc]
    ring
  rw [heq, Real.rpow_def_of_pos (mul_pos hc he), Real.log_mul hc.ne' he.ne',
    Real.rpow_def_of_pos hc]
  simp only [gaussianPDFReal_def, sub_zero, shape]
  let D := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  let A := -(y + Real.log c)^2 / (2 * (v : ℝ))
  let B := (Real.log c + Real.log (1 + Real.exp y)) * (-n)
  let A' := Real.log c * (-n / 2)
  let B' := (v : ℝ) * n^2 / 8
  let C' := n / 2 * y - n * Real.log (1 + Real.exp y)
  let D' := -(y + Real.log c + (v : ℝ) * n / 2)^2 / (2 * (v : ℝ))
  have hexp : A + B = A' + B' + C' + D' := by
    dsimp [A, B, A', B', C', D']
    field_simp [hv'.ne']
    ring
  change D * Real.exp A * Real.exp B =
    Real.exp A' * Real.exp B' * (Real.exp C' * (D * Real.exp D'))
  calc
    _ = D * Real.exp (A + B) := by rw [Real.exp_add, mul_assoc]
    _ = D * Real.exp (A' + B' + C' + D') := by rw [hexp]
    _ = _ := by simp only [Real.exp_add]; ring

end GaussianNegativeMoment

open MeasureTheory ProbabilityTheory OMA.S_mo_123589 GaussianNegativeMoment

theorem OMA.solution : type_of% @OMA.S_mo_123589.main := by
  intro c n v hc hn hv
  rw [integral_gaussianReal_eq_integral_smul hv.ne']
  simp only [smul_eq_mul]
  rw [← integral_add_right_eq_self
    (fun x : ℝ => gaussianPDFReal 0 v x * (c + Real.exp x) ^ (-n)) (Real.log c)]
  simp only [gaussian_tilt c n hc v hv, MeasureTheory.integral_const_mul]
  let a := Real.log c + (v : ℝ) * n / 2
  have hshift (y : ℝ) : y + Real.log c + (v : ℝ) * n / 2 = y + a := by
    unfold a
    ring
  simp only [hshift, convolution_cos hn hv a]
  have he :
      (∫ z : ℝ, Real.cos (a*z) * Real.exp ((v : ℝ)/2*(n^2/4-z^2)) * (gammaQuot n z).re) =
        Real.exp ((v : ℝ) * n ^ 2 / 8) *
          (∫ z : ℝ, Real.cos (a*z) * decay v z * (gammaQuot n z).re) := by
    rw [← MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only []
      rw [show (v : ℝ)/2*(n^2/4-z^2) = (v : ℝ)*n^2/8 + (-(v : ℝ)/2*z^2) by ring,
        Real.exp_add]
      unfold decay
      ring
  rw [show Real.log c + (v : ℝ) * n / 2 = a from rfl, he]
  ring
