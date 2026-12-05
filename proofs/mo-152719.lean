import OMAStatements.S_mo_152719
import Mathlib

open scoped FourierTransform

namespace Aux152719

open MeasureTheory Real

abbrev V := EuclideanSpace ℝ (Fin 1)

/-- the real part of the multiplier times the Gaussian -/
noncomputable def phi (b : ℝ) (ξ : V) : ℝ :=
  (1 + ‖ξ‖ ^ (2 * (1 / 4 : ℝ)))⁻¹ * Real.exp (-π ^ 2 * ‖ξ‖ ^ 2 / b)

noncomputable def gau (b : ℝ) (v : V) : ℂ := Complex.exp (-(b : ℂ) * ‖v‖ ^ 2)

lemma gau_integrable {b : ℝ} (hb : 0 < b) : Integrable (gau b) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (b : ℂ))
    (by simpa using hb) 0 (0 : V)
  have e : gau b = fun v : V => Complex.exp (-(b : ℂ) * ‖v‖ ^ 2) := rfl
  rw [e]
  simpa using h

lemma gau_eq (b : ℝ) (v : V) : gau b v = ((Real.exp (-b * ‖v‖ ^ 2) : ℝ) : ℂ) := by
  unfold gau; push_cast; rfl

lemma gau_norm (b : ℝ) (v : V) : ‖gau b v‖ = Real.exp (-b * ‖v‖ ^ 2) := by
  rw [gau_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- K is the real number J = L1 norm of the Gaussian -/
lemma gau_integral {b : ℝ} (hb : 0 < b) :
    ((π : ℂ) / b) ^ (Module.finrank ℝ V / 2 : ℂ) = ((∫ t : V, ‖gau b t‖ : ℝ) : ℂ) := by
  rw [← GaussianFourier.integral_cexp_neg_mul_sq_norm (V := V) (b := (b : ℂ)) (by simpa using hb),
    ← integral_complex_ofReal]
  congr 1
  ext t
  rw [gau_norm, ← gau_eq]; rfl

lemma J_pos {b : ℝ} (hb : 0 < b) : 0 < ∫ t : V, ‖gau b t‖ := by
  have h0 : 0 ≤ ∫ t : V, ‖gau b t‖ := integral_nonneg (fun t => norm_nonneg _)
  have hne : ((∫ t : V, ‖gau b t‖ : ℝ) : ℂ) ≠ 0 := by
    rw [← gau_integral hb, Ne, Complex.cpow_eq_zero_iff]
    have : (π : ℂ) / b ≠ 0 := by
      apply div_ne_zero
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hb.ne'
    simp [this]
  have : (∫ t : V, ‖gau b t‖) ≠ 0 := by
    intro h; apply hne; rw [h]; simp
  exact lt_of_le_of_ne h0 (Ne.symm this)

lemma fourier_gau {b : ℝ} (hb : 0 < b) (w : V) :
    𝓕 (gau b) w = ((∫ t : V, ‖gau b t‖ : ℝ) : ℂ) *
      ((Real.exp (-π ^ 2 * ‖w‖ ^ 2 / b) : ℝ) : ℂ) := by
  have h := fourier_gaussian_innerProductSpace (V := V) (b := (b : ℂ)) (by simpa using hb) w
  rw [gau_integral hb] at h
  have e : gau b = fun v : V => Complex.exp (-(b : ℂ) * ‖v‖ ^ 2) := rfl
  rw [e, h]
  push_cast
  rfl

lemma g_eq {b : ℝ} (hb : 0 < b) (ξ : V) :
    OMA.S_mo_152719.multiplier 1 1 (1 / 4) ξ * 𝓕 (gau b) ξ =
      ((∫ t : V, ‖gau b t‖ : ℝ) : ℂ) * ((phi b ξ : ℝ) : ℂ) := by
  rw [fourier_gau hb]
  unfold OMA.S_mo_152719.multiplier phi
  push_cast
  ring

lemma phi_cont (b : ℝ) : Continuous (phi b) := by
  unfold phi
  have h1 : Continuous (fun ξ : V => ‖ξ‖ ^ (2 * (1 / 4 : ℝ))) :=
    continuous_norm.rpow_const (fun x => Or.inr (by norm_num))
  have h2 : ∀ ξ : V, (1 + ‖ξ‖ ^ (2 * (1 / 4 : ℝ))) ≠ 0 := by
    intro ξ
    have := Real.rpow_nonneg (norm_nonneg ξ) (2 * (1 / 4 : ℝ))
    linarith
  exact ((continuous_const.add h1).inv₀ h2).mul (by fun_prop)

lemma phi_integrable {b : ℝ} (hb : 0 < b) : Integrable (phi b) := by
  -- gaussian with parameter π^2 / b
  have hb' : 0 < π ^ 2 / b := by positivity
  have hG : Integrable (fun ξ : V => ‖gau (π ^ 2 / b) ξ‖) := (gau_integrable hb').norm
  refine hG.mono' (phi_cont b).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro ξ
  rw [gau_norm]
  unfold phi
  have h0 := Real.rpow_nonneg (norm_nonneg ξ) (2 * (1 / 4 : ℝ))
  have h1 : (1 + ‖ξ‖ ^ (2 * (1 / 4 : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : 0 ≤ (1 + ‖ξ‖ ^ (2 * (1 / 4 : ℝ)))⁻¹ := by positivity
  have e : -(π ^ 2 / b) * ‖ξ‖ ^ 2 = -π ^ 2 * ‖ξ‖ ^ 2 / b := by ring
  rw [e, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := Real.exp_pos (-π ^ 2 * ‖ξ‖ ^ 2 / b)
  nlinarith

lemma phi_lower {N : ℝ} (hN : 1 ≤ N) :
    (1 + N)⁻¹ * Real.exp (-1) * (N ^ 2 * (volume (Metric.ball (0 : V) 1)).toReal)
      ≤ ∫ ξ : V, phi (π ^ 2 * N ^ 4) ξ := by
  have hb : 0 < π ^ 2 * N ^ 4 := by positivity
  have hN0 : 0 < N := by linarith
  have h1 : ∫ ξ in Metric.ball (0 : V) (N ^ 2), phi (π ^ 2 * N ^ 4) ξ
      ≤ ∫ ξ : V, phi (π ^ 2 * N ^ 4) ξ := by
    apply setIntegral_le_integral (phi_integrable hb)
    refine Filter.Eventually.of_forall (fun ξ => ?_)
    show 0 ≤ phi (π ^ 2 * N ^ 4) ξ
    unfold phi
    have h0 := Real.rpow_nonneg (norm_nonneg ξ) (2 * (1 / 4 : ℝ))
    positivity
  have hvol : (volume (Metric.ball (0 : V) (N ^ 2))).toReal =
      N ^ 2 * (volume (Metric.ball (0 : V) 1)).toReal := by
    rw [Measure.addHaar_ball_of_pos volume (0 : V) (by positivity : (0 : ℝ) < N ^ 2)]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ N ^ 2)]
  have h2 : ∫ ξ in Metric.ball (0 : V) (N ^ 2), ((1 + N)⁻¹ * Real.exp (-1))
      ≤ ∫ ξ in Metric.ball (0 : V) (N ^ 2), phi (π ^ 2 * N ^ 4) ξ := by
    apply setIntegral_mono_on _ (phi_integrable hb).integrableOn Metric.isOpen_ball.measurableSet
    · intro ξ hξ
      have hξ' : ‖ξ‖ < N ^ 2 := by simpa using hξ
      have hr : ‖ξ‖ ^ (2 * (1 / 4 : ℝ)) ≤ N := by
        have := Real.rpow_le_rpow (norm_nonneg ξ) hξ'.le (by norm_num : (0 : ℝ) ≤ 2 * (1 / 4 : ℝ))
        have e : (N ^ 2 : ℝ) ^ (2 * (1 / 4 : ℝ)) = N := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
        rwa [e] at this
      have h0 := Real.rpow_nonneg (norm_nonneg ξ) (2 * (1 / 4 : ℝ))
      unfold phi
      have ha : (1 + N)⁻¹ ≤ (1 + ‖ξ‖ ^ (2 * (1 / 4 : ℝ)))⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      have hb2 : Real.exp (-1) ≤ Real.exp (-π ^ 2 * ‖ξ‖ ^ 2 / (π ^ 2 * N ^ 4)) := by
        apply Real.exp_le_exp.2
        rw [le_div_iff₀ hb]
        have : ‖ξ‖ ^ 2 ≤ (N ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hξ'.le 2
        have hp : 0 < π ^ 2 := by positivity
        nlinarith
      exact mul_le_mul ha hb2 (Real.exp_pos _).le (by positivity)
    · exact integrableOn_const
  rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol] at h2
  linarith

end Aux152719

open MeasureTheory Real Aux152719

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152719.main) := by
  intro H
  obtain ⟨C, hC⟩ := H 1 one_pos 1 (1 / 4) one_pos (by norm_num)
  set c : ℝ := (volume (Metric.ball (0 : V) 1)).toReal with hc
  have hcpos : 0 < c := by
    apply ENNReal.toReal_pos
    · exact (Metric.measure_ball_pos volume (0 : V) one_pos).ne'
    · exact measure_ball_lt_top.ne
  set k : ℝ := Real.exp (-1) * c with hk
  have hkpos : 0 < k := by positivity
  set N : ℝ := max 1 (2 * C / k + 1) with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN2 : 2 * C / k < N := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hb : 0 < π ^ 2 * N ^ 4 := by positivity
  have hJ := J_pos hb
  have hg : Integrable (fun ξ : V => OMA.S_mo_152719.multiplier 1 1 (1 / 4) ξ *
      𝓕 (gau (π ^ 2 * N ^ 4)) ξ) := by
    simp_rw [g_eq hb]
    exact ((phi_integrable hb).ofReal).const_mul _
  have h := hC (gau (π ^ 2 * N ^ 4)) (gau_integrable hb) hg 0
  rw [Real.fourierInv_eq'] at h
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul] at h
  simp_rw [g_eq hb] at h
  rw [integral_const_mul, integral_complex_ofReal, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hJ] at h
  have hI := phi_lower hN1
  have h3 : |∫ ξ : V, phi (π ^ 2 * N ^ 4) ξ| ≤ C := by
    rw [mul_comm C] at h
    exact le_of_mul_le_mul_left h hJ
  have h4 := (le_abs_self _).trans h3
  have h5 : C < (1 + N)⁻¹ * Real.exp (-1) * (N ^ 2 * c) := by
    have e : (1 + N)⁻¹ * Real.exp (-1) * (N ^ 2 * c) = k * (N ^ 2 / (1 + N)) := by
      rw [hk]; field_simp
    rw [e]
    have h6 : N / 2 ≤ N ^ 2 / (1 + N) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h7 : C < k * (N / 2) := by
      rw [div_lt_iff₀ hkpos] at hN2; linarith
    nlinarith
  linarith
