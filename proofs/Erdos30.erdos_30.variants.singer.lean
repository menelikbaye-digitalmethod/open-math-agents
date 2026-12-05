import FormalConjectures.ErdosProblems.«30»

/-!
Singer's lower bound follows from the trace-zero plane in a cubic finite-field extension.
A compactly supported Fourier test gives a prime power in each sufficiently large
multiplicative interval of fixed relative width.
-/

/-
The Fourier identities below adapt Mathlib's Wiener–Ikehara proof.
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving.
Source: https://github.com/leanprover-community/mathlib4/blob/4e3e35e1776720305136144319b8f5a7b9501796/Mathlib/NumberTheory/LSeries/WienerIkehara.lean
-/

namespace OMA.SingerProof

open Complex MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff ComplexConjugate

private theorem fourier_dilate (f g : 𝓢(ℝ, ℂ)) {r : ℝ} (hr : 0 < r)
    (hg : ∀ x, g x = f (r * x)) (u : ℝ) :
    𝓕 g u = r⁻¹ • 𝓕 f (r⁻¹ * u) := by
  simp only [fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  nth_rw 1 [← abs_of_pos (inv_pos.mpr hr)]
  rw [← Measure.integral_comp_mul_left _ r]
  apply integral_congr_ae
  filter_upwards with x
  rw [hg, show -2 * Real.pi * x * u = -2 * Real.pi * (r * x) * (r⁻¹ * u) by
    field_simp]

private theorem intervalTest {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧ 0 < (ψ 0).re ∧
      ∀ u : ℝ, δ ≤ |2 * Real.pi * u| → ((𝓕 ψ) u).re ≤ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let f₀ (x : ℝ) := (b x : ℂ)
  let g₀ (x : ℝ) := f₀ (-x)
  have hf : HasCompactSupport f₀ := b.hasCompactSupport.comp_left ofReal_zero
  have hg : HasCompactSupport g₀ := by
    simpa [g₀, neg_one_smul] using hf.comp_smul (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))
  have hfs : ContDiff ℝ ∞ f₀ := ofRealCLM.contDiff.comp b.contDiff
  let f := hf.toSchwartzMap hfs
  let g := hg.toSchwartzMap (hfs.comp contDiff_neg)
  let mul := ContinuousLinearMap.mul ℂ ℂ
  let P := SchwartzMap.convolution mul f g
  have hconv (x : ℝ) :
      P x = ∫ t : ℝ, f t * g (x - t) := by
    rw [SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
    rfl
  have hP : HasCompactSupport P := by
    have heq : (P : ℝ → ℂ) = MeasureTheory.convolution f g mul volume := by
      exact funext (SchwartzMap.convolution_apply mul f g)
    rw [heq]
    exact hf.convolution mul hg
  have hP₀ : 0 < (P 0).re := by
    rw [hconv]
    have heq (t : ℝ) : f t * g (0 - t) = ((b t ^ 2 : ℝ) : ℂ) := by
      simp [f, g, f₀, g₀, pow_two]
    rw [integral_congr_ae (.of_forall heq), integral_complex_ofReal, ofReal_re]
    apply (b.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := 0) (by simpa only [pow_two, Pi.mul_apply] using b.hasCompactSupport.mul_left)
      (fun _ ↦ sq_nonneg _)
    change b 0 ^ 2 ≠ 0
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    norm_num
  have hconj (u : ℝ) : 𝓕 g u = conj (𝓕 f u) := by
    simp only [fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    rw [← integral_neg_eq_self (f := fun x : ℝ ↦ conj (cexp (↑(-2 * Real.pi * x * u) * I) • f x))]
    apply integral_congr_ae
    filter_upwards with x
    simp [f, g, f₀, g₀, smul_eq_mul, ← exp_conj, map_ofNat]
  have hnonneg (u : ℝ) : 0 ≤ ((𝓕 P) u).re := by
    have hmul : 𝓕 P u = (𝓕 f u) * (𝓕 g u) := by
      rw [SchwartzMap.fourier_convolution]
      rfl
    rw [hmul, hconj, mul_re]
    simp only [conj_re, conj_im]
    nlinarith [sq_nonneg ((𝓕 f u).re), sq_nonneg ((𝓕 f u).im)]

  -- Adding a small second derivative puts a quadratic sign change in the transform.
  let D := SchwartzMap.derivCLM ℂ ℂ
  let a := (P 0).re / (2 * (|(D (D P) 0).re| + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  let B := P + a • D (D P)
  have hB₀ : 0 < (B 0).re := by
    have hhalf : a * (|(D (D P) 0).re| + 1) = (P 0).re / 2 := by
      have hn : |(D (D P) 0).re| + 1 ≠ 0 := by positivity
      dsimp [a]
      field_simp
    have hlo := mul_le_mul_of_nonneg_left (neg_abs_le (D (D P) 0).re) ha.le
    simp only [B, add_apply, smul_apply, add_re, real_smul, re_ofReal_mul]
    nlinarith
  have hD (F : 𝓢(ℝ, ℂ)) (hF : HasCompactSupport F) : HasCompactSupport (D F) :=
    hF.of_isClosed_subset (isClosed_tsupport _) (tsupport_derivCLM_subset ℂ F)
  have hB : HasCompactSupport B := hP.add (hD _ (hD _ hP)).smul_left
  have hfourierD (F : 𝓢(ℝ, ℂ)) (u : ℝ) :
      𝓕 (D F) u = 2 * Real.pi * I * u * 𝓕 F u := by
    have hderiv : ((D F : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv F :=
      funext (derivCLM_apply ℂ F)
    simpa [D, fourier_coe, hderiv, smul_eq_mul] using
      congrFun (Real.fourier_deriv F.integrable F.differentiable
        (hderiv ▸ (D F).integrable)) u
  have hfourierB (u : ℝ) :
      𝓕 B u = (↑(1 - a * (2 * Real.pi * u) ^ 2 : ℝ) : ℂ) * 𝓕 P u := by
    simp only [B, FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply,
      smul_apply, hfourierD, real_smul]
    push_cast
    ring_nf
    rw [I_sq]
    ring

  -- Dilation makes the positive window as narrow as prescribed.
  let r := δ * Real.sqrt a
  have hr : 0 < r := mul_pos hδ (Real.sqrt_pos_of_pos ha)
  have hr₂ : r ^ 2 = δ ^ 2 * a := by simp [r, mul_pow, Real.sq_sqrt ha.le]
  have hc : HasCompactSupport (fun x : ℝ ↦ B (r * x)) := by
    simpa only [smul_eq_mul] using hB.comp_smul hr.ne'
  let ψ := hc.toSchwartzMap ((B.smooth ⊤).comp (by fun_prop))
  refine ⟨ψ, hc, ?_, fun u hu ↦ ?_⟩
  · simpa [ψ] using hB₀
  rw [fourier_dilate B ψ hr (fun _ ↦ rfl), hfourierB]
  have hsq : δ ^ 2 ≤ (2 * Real.pi * u) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hu 2
  have hfac : 1 - a * (2 * Real.pi * (r⁻¹ * u)) ^ 2 ≤ 0 := by
    rw [sub_nonpos, show a * (2 * Real.pi * (r⁻¹ * u)) ^ 2 =
        (2 * Real.pi * u) ^ 2 * a / r ^ 2 by ring, one_le_div (by positivity), hr₂]
    exact mul_le_mul_of_nonneg_right hsq ha.le
  simp only [real_smul, re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le)
    (mul_nonpos_of_nonpos_of_nonneg hfac (hnonneg _))

end OMA.SingerProof

namespace OMA.SingerProof

noncomputable section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries SchwartzMap
open scoped Topology ArithmeticFunction.vonMangoldt

private abbrev mangoldt (n : ℕ) : ℂ := Λ n

private abbrev regularPart : ℂ → ℂ :=
  ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (q := 1) 1

private theorem regularPart_eq {s : ℂ} (hs : 1 < s.re) :
    regularPart s = LSeries mangoldt s - 1 / (s - 1) := by
  have he := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
  simp only [regularPart, he, ArithmeticFunction.vonMangoldt.residueClass, Nat.totient_one,
    Nat.cast_one, inv_one, one_div, sub_left_inj]
  apply LSeries_congr
  intro n _
  simp only [ofReal_inj, indicator_apply_eq_self, mem_ofPred_eq]
  exact fun hn ↦ absurd (Subsingleton.eq_one _) hn

private theorem regularPart_continuous : ContinuousOn regularPart {s | 1 ≤ s.re} :=
  ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux 1

private def smoothedSum (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  ∑' n, term mangoldt σ n * φ ((2 * π)⁻¹ * log (n / x))

private def poleTerm (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  (↑(x ^ (1 - σ)) : ℂ) *
    ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * φ ((2 * π)⁻¹ * u)

private theorem fourierChar_log {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (𝐞 (t * log x / (2 * π)) : ℂ) = (x : ℂ) ^ ((t : ℂ) * I) := by
  rw [fourierChar_apply, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le]
  push_cast
  congr 1
  field_simp

private theorem smoothedSum_fourier {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ) :
    smoothedSum σ (𝓕 ψ) x = ∫ t : ℝ, LSeries mangoldt (σ + t * I) * ψ t * x ^ (t * I) := by
  calc
    _ = ∑' n, ∫ t, term mangoldt σ n * 𝐞 (-((2 * π)⁻¹ * log (n / x) * t)) • ψ t := by
      simp [smoothedSum, fourier_coe, Real.fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term mangoldt σ n‖).mono' (by fun_prop)
          (.of_forall fun t ↦ by simp)
      · simpa [integral_const_mul] using (ArithmeticFunction.LSeriesSummable_vonMangoldt
          (s := (σ : ℂ)) (by simpa using hσ)).norm.mul_right (∫ t, ‖ψ t‖)
    _ = _ := by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases hn : n = 0
      · simp_all
      have hn' : (0 : ℝ) < n := by positivity
      have harg : -((2 * π)⁻¹ * log (n / x) * t) = t * log x / (2 * π) - t * log n / (2 * π) := by
        rw [log_div hn'.ne' hx.ne']
        ring
      rw [harg, AddChar.map_sub_eq_div, Circle.smul_def, Circle.coe_div,
        fourierChar_log hx, fourierChar_log hn']
      simp [term, hn, cpow_add, field]

private theorem integral_laplace {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
    (∫ u in Ioi (-log x), cexp (-z * (u : ℂ))) = (x : ℂ) ^ z / z := by
  rw [integral_exp_mul_complex_Ioi (a := -z) (by simpa) (-log x),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le]
  push_cast
  simp [mul_comm]

private theorem poleTerm_fourier {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ) :
    poleTerm σ (𝓕 ψ) x = ∫ t, (1 / (σ + t * I - 1)) * ψ t * x ^ (t * I) := by
  have hint : IntegrableOn (fun u ↦ rexp (-u * (σ - 1))) (Ici (-log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simp_rw [show ∀ u : ℝ, -u * (σ - 1) = -(σ - 1) * u from fun u ↦ by ring]
    exact exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ)
  rw [poleTerm]
  calc
    _ = ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x),
        ∫ t, (rexp (-u * (σ - 1)) : ℂ) • 𝐞 (-(t * ((2 * π)⁻¹ * u))) • ψ t := by
      simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
    _ = ↑(x ^ (1 - σ)) * ∫ t, ∫ u in Ici (-log x), _ := by
      rw [integral_integral_swap]
      exact (Integrable.mul_prod hint ψ.integrable.norm).mono' (by fun_prop)
        (.of_forall fun ⟨u, t⟩ ↦ by simp [Complex.norm_exp])
    _ = _ := by
      rw [← integral_const_mul]
      congr with t
      simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
      have hI : ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * ((2 * π)⁻¹ * u))) =
          ∫ u in Ioi (-log x), cexp (-(σ - 1 + t * I) * u) := by
        rw [integral_Ici_eq_integral_Ioi]
        congr with u
        push_cast [fourierChar_apply, ← Complex.exp_add]
        congr
        field
      have hx' : (x : ℂ) ≠ 0 := mod_cast hx.ne'
      rw [← mul_assoc, hI, integral_laplace hx (by simpa using hσ),
        ofReal_cpow hx.le, mul_div_assoc', ← cpow_add _ _ hx']
      push_cast
      rw [show 1 - (σ : ℂ) + (σ - 1 + t * I) = t * I by ring]
      ring

private def errorIntegral (ψ : 𝓢(ℝ, ℂ)) (σ x : ℝ) : ℂ :=
  ∫ t : ℝ, regularPart (σ + t * I) * ψ t * x ^ (t * I)

private theorem continuous_cpow_imag {x : ℝ} (hx : 0 < x) :
    Continuous fun t : ℝ ↦ (x : ℂ) ^ ((t : ℂ) * I) :=
  (continuous_ofReal.mul continuous_const).const_cpow (.inl (ofReal_ne_zero.mpr hx.ne'))

private theorem smoothedSum_eq {ψ : 𝓢(ℝ, ℂ)} (hψ : HasCompactSupport ψ)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) :
    smoothedSum σ (𝓕 ψ) x = errorIntegral ψ σ x + poleTerm σ (𝓕 ψ) x := by
  have hσt (t : ℝ) : 1 < (σ + t * I).re := by simpa using hσ
  have (t : ℝ) : (σ : ℂ) + t * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  have hGc : Continuous fun t : ℝ ↦ regularPart (σ + t * I) :=
    regularPart_continuous.comp_continuous (by fun_prop) fun t ↦ (hσt t).le
  have hint₁ : Integrable fun t : ℝ ↦ regularPart (σ + t * I) * ψ t * x ^ (t * I) :=
    ((hGc.mul ψ.continuous).mul (continuous_cpow_imag hx)).integrable_of_hasCompactSupport
      hψ.mul_left.mul_right
  have hint₂ : Integrable fun t : ℝ ↦ 1 / (σ + t * I - 1) * ψ t * x ^ (t * I) :=
    Continuous.integrable_of_hasCompactSupport ((by fun_prop : Continuous fun t : ℝ ↦
      1 / (σ + t * I - 1) * ψ t).mul (continuous_cpow_imag hx)) hψ.mul_left.mul_right
  rw [errorIntegral, smoothedSum_fourier ψ hx hσ, poleTerm_fourier ψ hx hσ,
    ← integral_add hint₁ hint₂]
  apply integral_congr_ae
  filter_upwards with t
  rw [regularPart_eq (hσt t)]
  ring

private theorem poleTerm_one (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    poleTerm 1 φ x = ∫ u in Ici (-log x), φ ((2 * π)⁻¹ * u) := by simp [poleTerm]

private theorem tendsto_poleTerm (ψ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (poleTerm · (𝓕 ψ) x) (𝓝[>] 1) (𝓝 (poleTerm 1 (𝓕 ψ) x)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  simp only [poleTerm]
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ x * ‖𝓕 ψ ((2 * π)⁻¹ * t)‖)
    (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 ψ).integrable.comp_mul_left' (by positivity)).norm.const_mul x).restrict
    (.of_forall fun t ↦ (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ₁, hσ₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : -log x ≤ t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
  gcongr
  calc
    rexp (-t * (σ - 1)) ≤ rexp (log x) := exp_le_exp.mpr (by nlinarith [log_nonneg hx])
    _ = x := exp_log hx₀

private theorem tendsto_errorIntegral (ψ : 𝓢(ℝ, ℂ)) (hψ : HasCompactSupport ψ)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun σ ↦ errorIntegral ψ σ x) (𝓝[>] 1) (𝓝 (errorIntegral ψ 1 x)) := by
  have hcont : ContinuousOn (fun σ ↦ errorIntegral ψ σ x) (Ici 1) := by
    refine continuousOn_integral_of_compact_support hψ.isCompact ?_ fun σ t _ ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]
    refine ((regularPart_continuous.comp (by fun_prop) fun p hp ↦ ?_).mul
      (ψ.continuous.comp continuous_snd).continuousOn).mul
        ((continuous_cpow_imag hx).comp continuous_snd).continuousOn
    simpa using (mem_prod.mp hp).1
  exact (hcont 1 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

private theorem oscillatory_limit (f : ℝ → ℂ) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, f t * x ^ (t * I)) atTop (𝓝 0) := by
  refine ((Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right
    ((tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos))
    _root_.atBot_le_cocompact).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change 𝓕 f (-log x * (2 * π)⁻¹) = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, mul_comm _ (f t), cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← ofReal_log hx.le]
  congr 2
  push_cast
  field_simp

private theorem poleLimit (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (poleTerm 1 (𝓕 ψ)) atTop (𝓝 ((2 * π : ℝ) • ψ 0)) := by
  let f (u : ℝ) := (𝓕 ψ) ((2 * π)⁻¹ * u)
  have hf : Integrable f := (𝓕 ψ).integrable.comp_mul_left' (by positivity)
  have hi : (𝓕⁻ (𝓕 ψ)) 0 = ψ 0 := by simp
  rw [fourierInv_coe, Real.fourierInv_eq] at hi
  have hwhole : (∫ u, f u) = (2 * π : ℝ) • ψ 0 := by
    calc
      _ = |2 * π| • ∫ u : ℝ, 𝓕 ψ u :=
        Measure.integral_comp_inv_mul_left (fun u : ℝ ↦ 𝓕 ψ u) (2 * π)
      _ = _ := by simpa [abs_of_pos two_pi_pos] using congrArg ((2 * π : ℝ) • ·) hi
  have hlimit := (tendsto_integral_Iio_zero (μ := volume) (f := f)
    (tendsto_neg_atBot_iff.mpr tendsto_log_atTop)).const_sub (∫ u, f u)
  rw [← hwhole, ← sub_zero (∫ u, f u)]
  refine hlimit.congr fun x ↦ ?_
  rw [poleTerm_one]
  change (∫ u, f u) - (∫ u in Iio (-log x), f u) = ∫ u in Ici (-log x), f u
  simpa only [compl_Iio] using (setIntegral_compl measurableSet_Iio hf (s := Iio (-log x))).symm

private theorem term_real (σ : ℝ) (n : ℕ) :
    term mangoldt σ n = ((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term]
  rw [term_of_ne_zero hn, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast]

private theorem summable_smoothed (φ : 𝓢(ℝ, ℂ)) (x : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n ↦ term mangoldt σ n * φ ((2 * π)⁻¹ * log (n / x)) := by
  apply Summable.of_norm
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ))
      (by simpa using hσ)).norm.mul_right (SchwartzMap.seminorm ℝ 0 0 φ))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)

/-- A compactly supported Fourier test detects prime powers in a fixed logarithmic window. -/
private theorem primePowersFromTest {δ : ℝ} {ψ : 𝓢(ℝ, ℂ)} (hψ : HasCompactSupport ψ)
    (hpos : 0 < (ψ 0).re) (hsign : ∀ u : ℝ, δ ≤ |2 * π * u| → ((𝓕 ψ) u).re ≤ 0) :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, IsPrimePow n ∧ |log (n / x)| < δ := by
  have ht : Tendsto (fun x ↦ errorIntegral ψ 1 x + poleTerm 1 (𝓕 ψ) x) atTop
      (𝓝 ((2 * π : ℝ) • ψ 0)) := by
    simpa [errorIntegral] using (oscillatory_limit (fun t ↦ regularPart (1 + t * I) * ψ t)).add
      (poleLimit ψ)
  have hpositive := ((continuous_re.tendsto _).comp ht).eventually_const_lt
    (by simpa [real_smul, re_ofReal_mul] using mul_pos two_pi_pos hpos)
  filter_upwards [hpositive, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  by_contra! hnone
  have ht' := (tendsto_errorIntegral ψ hψ (zero_lt_one.trans_le hx₁)).add (tendsto_poleTerm ψ hx₁)
  have hle : (errorIntegral ψ 1 x + poleTerm 1 (𝓕 ψ) x).re ≤ 0 := by
    refine le_of_tendsto ((continuous_re.tendsto _).comp ht') ?_
    refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) ↦ ?_
    change (errorIntegral ψ σ x + poleTerm σ (𝓕 ψ) x).re ≤ 0
    rw [← smoothedSum_eq hψ (zero_lt_one.trans_le hx₁) hσ, smoothedSum,
      Complex.re_tsum (summable_smoothed (𝓕 ψ) x hσ)]
    refine tsum_nonpos fun n ↦ ?_
    rw [term_real, re_ofReal_mul]
    by_cases hn : IsPrimePow n
    · apply mul_nonpos_of_nonneg_of_nonpos
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      · apply hsign
        simpa only [← mul_assoc, mul_inv_cancel₀ two_pi_pos.ne', one_mul] using hnone n hn
    · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
  exact (not_lt_of_ge hle) hx

end

end OMA.SingerProof

namespace OMA.SingerProof

open scoped LinearAlgebra.Projectivization
open Submodule

private theorem singer_extension (K L : Type) [Field K] [Field L] [Algebra K L]
    [Finite K] [Finite L] (hdegree : Module.finrank K L = 3) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Nat.card K ^ 2 + Nat.card K + 1) ∧
      IsSidon (A : Set ℕ) ∧ A.card = Nat.card K + 1 := by
  classical
  let T := Algebra.trace K L
  let U := LinearMap.ker T
  let scalars := Units.map (algebraMap K L).toMonoidHom
  let H := scalars.range
  let π := QuotientGroup.mk' H
  have sameClass {a b : Lˣ} : π a = π b ↔ ∃ c : K, c • (b : L) = (a : L) := by
    change (a : Lˣ ⧸ H) = b ↔ _
    rw [QuotientGroup.eq_iff_div_mem]
    constructor
    · rintro ⟨k, hk⟩
      have hk' : scalars k * b = a := by rw [hk, div_mul_cancel]
      exact ⟨k, by
        simpa [Algebra.smul_def, scalars] using congrArg (fun u : Lˣ ↦ (u : L)) hk'⟩
    · rintro ⟨k, hk⟩
      have hk₀ : k ≠ 0 := by
        intro h
        rw [h, zero_smul] at hk
        exact a.ne_zero hk.symm
      have hmul : scalars (Units.mk0 k hk₀) * b = a :=
        Units.ext (by simpa [Algebra.smul_def, scalars] using hk)
      exact ⟨Units.mk0 k hk₀, by rw [← hmul, mul_div_cancel_right]⟩

  -- A non-scalar ratio determines a plane whose trace-orthogonal space is a line.
  have uniqueProduct {a b c d : Lˣ} (ha : T a = 0) (hb : T b = 0)
      (hc : T c = 0) (hd : T d = 0) (h : π a * π c = π b * π d) :
      π a = π b ∨ π c = π b := by
    by_cases hab : π a = π b
    · exact Or.inl hab
    right
    let r : Lˣ := a / b
    have hrb : (r : L) * (b : L) = (a : L) :=
      congrArg (fun u : Lˣ ↦ (u : L)) (div_mul_cancel a b)
    have hrc : π (r * c) = π d := by
      rw [map_mul, show r = a / b from rfl, map_div]
      calc
        _ = (π a * π c) / π b := div_mul_eq_mul_div _ _ _
        _ = _ := by rw [h, mul_comm (π b), mul_div_cancel_right]
    obtain ⟨k, hk⟩ := sameClass.mp hrc
    change k • (d : L) = (r : L) * (c : L) at hk
    have hr : (r : L) ∉ span K {(1 : L)} := by
      intro hr
      obtain ⟨s, hs⟩ := mem_span_singleton.mp hr
      apply hab
      refine sameClass.mpr ⟨s, ?_⟩
      rw [Algebra.smul_def, mul_one] at hs
      rw [Algebra.smul_def, hs, hrb]
    let W := span K {(1 : L)} ⊔ span K {(r : L)}
    let B := Algebra.traceForm K L
    have hW : Module.finrank K W = 2 := by
      change Module.finrank K (span K {(1 : L)} ⊔ span K {(r : L)} : Submodule K L) = 2
      rw [finrank_sup_span_singleton hr, finrank_span_singleton (one_ne_zero : (1 : L) ≠ 0)]
    have inOrthogonal {v : L} (hv : T v = 0) (hrv : T ((r : L) * v) = 0) :
        v ∈ B.orthogonal W := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      have hle : W ≤ LinearMap.ker (B.flip v) := by
        apply sup_le <;> rw [span_le, Set.singleton_subset_iff]
        · exact LinearMap.mem_ker.mpr (by simpa [B, Algebra.traceForm_apply, T] using hv)
        · exact LinearMap.mem_ker.mpr (by simpa [B, Algebra.traceForm_apply, T] using hrv)
      exact fun w hw ↦ hle hw
    have hb' := inOrthogonal hb (by rw [hrb, ha])
    have hc' := inOrthogonal hc (by rw [← hk, map_smul, hd, smul_zero])
    have hline : Module.finrank K (B.orthogonal W) = 1 := by
      rw [LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate K L), hdegree, hW]
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hline hb' b.ne_zero] at hc'
    exact sameClass.mpr (mem_span_singleton.mp hc')

  -- Each point of the trace-zero plane gives one distinct coset of the scalar units.
  let repr (x : ℙ K U) : Lˣ := Units.mk0 x.rep.val (by simpa using x.rep_nonzero)
  let q (x : ℙ K U) := π (repr x)
  have trace_repr (x : ℙ K U) : T (repr x) = 0 := LinearMap.mem_ker.mp x.rep.property
  have q_inj : Function.Injective q := by
    intro x y h
    obtain ⟨k, hk⟩ := sameClass.mp h
    have hrs : k • y.rep = x.rep := Subtype.ext hk
    simpa only [Projectivization.mk_rep] using
      (Projectivization.mk_eq_mk_iff' K _ _ x.rep_nonzero y.rep_nonzero).2 ⟨k, hrs⟩
  have hU : Module.finrank K U = 2 := by
    have hr := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective K L), finrank_top,
      Module.finrank_self] at hr
    change 1 + Module.finrank K U = Module.finrank K L at hr
    omega
  let M := Nat.card K ^ 2 + Nat.card K + 1
  have hH : Nat.card H = Nat.card K - 1 := by
    change Nat.card (Set.range scalars) = _
    rw [← Nat.card_congr (Equiv.ofInjective scalars
      (Units.map_injective (algebraMap K L).injective)), Nat.card_units]
  have hM : Nat.card (Lˣ ⧸ H) = M := by
    have hidx := H.index_mul_card
    have hL : Nat.card L = Nat.card K ^ 3 := by
      rw [Module.natCard_eq_pow_finrank (K := K), hdegree]
    rw [Subgroup.index_eq_card, hH, Nat.card_units, hL] at hidx
    have hk : 1 < Nat.card K := Finite.one_lt_card
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < Nat.card K - 1)
    rw [hidx]
    have hk3 : 1 ≤ Nat.card K ^ 3 := Nat.succ_le_of_lt (pow_pos (zero_lt_one.trans hk) _)
    zify [hk.le, hk3]
    dsimp [M]
    ring
  let : NeZero M := ⟨by dsimp [M]; omega⟩
  let : IsCyclic (Lˣ ⧸ H) := isCyclic_of_surjective π (QuotientGroup.mk'_surjective H)
  let e : Additive (Lˣ ⧸ H) ≃+ ZMod M :=
    (zmodAddCyclicAddEquiv (G := Additive (Lˣ ⧸ H)) inferInstance).symm.trans
      (ZMod.ringEquivCongr hM).toAddEquiv
  let code (x : ℙ K U) := e (Additive.ofMul (q x))
  let liftNat (x : ℙ K U) := (code x).val + 1
  have hinj : Function.Injective liftNat := fun x y h ↦
    q_inj (e.injective (ZMod.val_injective M (Nat.add_right_cancel h)))
  let := Fintype.ofFinite (ℙ K U)
  refine ⟨Finset.univ.map ⟨liftNat, hinj⟩, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hn
    exact Finset.mem_Icc.mpr ⟨by dsimp [liftNat]; omega,
      Nat.succ_le_of_lt (ZMod.val_lt (code x))⟩
  · intro a ha b hb c hc d hd h
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hc)
    obtain ⟨d, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hd)
    change liftNat a + liftNat c = liftNat b + liftNat d at h
    have hv : (code a).val + (code c).val = (code b).val + (code d).val := by
      dsimp [liftNat] at h
      omega
    have hz : code a + code c = code b + code d := by
      simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using
        congrArg (fun n : ℕ ↦ (n : ZMod M)) hv
    have hq : q a * q c = q b * q d := by
      change Additive.ofMul (q a * q c) = Additive.ofMul (q b * q d)
      apply e.injective
      change e (Additive.ofMul (q a) + Additive.ofMul (q c)) =
        e (Additive.ofMul (q b) + Additive.ofMul (q d))
      simpa only [code, map_add] using hz
    rcases uniqueProduct (trace_repr a) (trace_repr b) (trace_repr c) (trace_repr d) hq with h₁ | h₂
    · have hab := q_inj h₁
      subst b
      exact Or.inl ⟨rfl, Nat.add_left_cancel h⟩
    · have hcb := q_inj h₂
      subst b
      exact Or.inr ⟨Nat.add_right_cancel (h.trans (add_comm _ _)), rfl⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank_two K U hU]

private theorem singer_prime_power (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((p ^ k) ^ 2 + p ^ k + 1) ∧
      IsSidon (A : Set ℕ) ∧ A.card = p ^ k + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let L := GaloisField p (k * 3)
  have hK : Module.finrank (ZMod p) K = k := GaloisField.finrank p hk.ne'
  have hL : Module.finrank (ZMod p) L = k * 3 :=
    GaloisField.finrank p (Nat.mul_ne_zero hk.ne' (by decide))
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := K) (L := L)
    (by rw [hK, hL]; exact dvd_mul_right k 3)
  let : Algebra K L := f.toRingHom.toAlgebra
  let : IsScalarTower (ZMod p) K L := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have hdegree : Module.finrank K L = 3 := by
    have h := Module.finrank_mul_finrank (ZMod p) K L
    rw [hK, hL] at h
    exact Nat.eq_of_mul_eq_mul_left hk h
  simpa [K, GaloisField.card p k hk.ne'] using singer_extension K L hdegree

end OMA.SingerProof

open Filter
open OMA.SingerProof

theorem OMA.solution : type_of% @Erdos30.erdos_30.variants.singer := by
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨ψ, hψ, hpos, hsign⟩ := intervalTest hδ
  let x (N : ℕ) := Real.exp (-δ) * ((N : ℝ).sqrt - 1)
  have hs : Tendsto (fun N : ℕ ↦ (N : ℝ).sqrt - 1) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right atTop (-1)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hx : Tendsto x atTop atTop := hs.const_mul_atTop (Real.exp_pos _)
  filter_upwards [hx.eventually (primePowersFromTest hψ hpos hsign), hs.eventually
    (eventually_gt_atTop (0 : ℝ))] with N ⟨q, hq, hwindow⟩ hS
  obtain ⟨p, k, hp, hk, hpow⟩ := (isPrimePow_nat_iff q).mp hq
  obtain ⟨A, hA, hSidon, hcard⟩ := singer_prime_power p k hp hk
  rw [hpow] at hA hcard
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (hpow ▸ pow_pos hp.pos k)
  have hx₀ : 0 < x N := mul_pos (Real.exp_pos _) hS
  have hl := Real.exp_lt_exp.mpr (abs_lt.mp hwindow).1
  have hu := Real.exp_lt_exp.mpr (abs_lt.mp hwindow).2
  rw [Real.exp_log (div_pos hq₀ hx₀), lt_div_iff₀ hx₀] at hl
  rw [Real.exp_log (div_pos hq₀ hx₀), div_lt_iff₀ hx₀] at hu
  have hup : Real.exp δ * x N = (N : ℝ).sqrt - 1 := by
    simp [x, ← mul_assoc, ← Real.exp_add]
  have hlow : 1 - ε ≤ Real.exp (-δ) * Real.exp (-δ) := by
    rw [← Real.exp_add, show -δ + -δ = -ε by dsimp [δ]; ring]
    linarith [Real.add_one_le_exp (-ε)]
  have hlower : (1 - ε) * ((N : ℝ).sqrt - 1) < (q : ℝ) :=
    (mul_le_mul_of_nonneg_right hlow hS.le).trans_lt (by simpa only [x, mul_assoc] using hl)
  have hsize : (1 - ε) * (N : ℝ).sqrt ≤ (q : ℝ) + 1 := by linarith
  have hq₁ : (q : ℝ) + 1 ≤ (N : ℝ).sqrt := by rw [hup] at hu; linarith
  have hsq : (q + 1) ^ 2 ≤ N := by
    exact_mod_cast calc
      ((q : ℝ) + 1) ^ 2 ≤ (N : ℝ).sqrt ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq₁ _
      _ = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hAN : A ⊆ Finset.Icc 1 N :=
    hA.trans (Finset.Icc_subset_Icc_right (hsq.trans' (by nlinarith)))
  have hmax : A.card ≤ Erdos30.h N := by
    show A.card ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 N)
    unfold Finset.maxSidonSubsetCard
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAN, hSidon⟩)
  rw [hcard] at hmax
  exact hsize.trans (by exact_mod_cast hmax)
