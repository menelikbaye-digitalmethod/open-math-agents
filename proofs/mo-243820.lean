import OMAStatements.S_mo_243820

namespace OMA.Proof_mo_243820

open MeasureTheory Real Filter Topology
open scoped FourierTransform

private lemma integrable_inv_sq_add (a : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) := by
  have hmin : 0 < min (a ^ 2) 1 := lt_min (sq_pos_of_pos ha) zero_lt_one
  refine (integrable_inv_one_add_sq.const_mul (min (a ^ 2) 1)⁻¹).mono' ?_ ?_
  · exact ((continuous_const.add (continuous_pow 2)).inv₀
      (fun t => (show (0 : ℝ) < a ^ 2 + t ^ 2 by positivity).ne')).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle : min (a ^ 2) 1 * (1 + t ^ 2) ≤ a ^ 2 + t ^ 2 := by
      have h1 : min (a ^ 2) 1 ≤ a ^ 2 := min_le_left _ _
      have h2 : min (a ^ 2) 1 ≤ 1 := min_le_right _ _
      nlinarith [sq_nonneg t]
    calc (a ^ 2 + t ^ 2)⁻¹ ≤ (min (a ^ 2) 1 * (1 + t ^ 2))⁻¹ :=
          inv_anti₀ (mul_pos hmin (by positivity)) hle
      _ = (min (a ^ 2) 1)⁻¹ * (1 + t ^ 2)⁻¹ := by rw [mul_inv]

private lemma integrable_inv_one_add_mul_sq (c : ℝ) (hc : 0 < c) :
    Integrable (fun t : ℝ => (1 + c ^ 2 * t ^ 2)⁻¹) := by
  have h1 : Integrable (fun t : ℝ => (1 / c ^ 2) * ((1 / c) ^ 2 + t ^ 2)⁻¹) :=
    (integrable_inv_sq_add (1 / c) (by positivity)).const_mul (1 / c ^ 2)
  refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
  have hc0 : c ≠ 0 := hc.ne'
  field_simp

private lemma integral_cos_div_one_add_sq (c s : ℝ) (hc : 0 < c) (hs : 0 ≤ s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.cos (s * t) / (1 + c ^ 2 * t ^ 2) =
      Real.pi / (2 * c) * Real.exp (-s / c) := by
  set a : ℝ := 1 / c
  have ha : 0 < a := by positivity
  let g : ℝ → ℂ := fun y => Complex.exp (-(a : ℂ) * (|y| : ℝ))
  have hg_cont : Continuous g := by fun_prop
  have hg_Ioi_eq : Set.EqOn g (fun y => Complex.exp (-(a : ℂ) * (y : ℂ))) (Set.Ioi 0) := by
    intro y hy
    simp only [g, Set.mem_Ioi] at hy ⊢
    rw [abs_of_pos hy]
  have hg_Iic_eq : Set.EqOn g (fun y => Complex.exp ((a : ℂ) * (y : ℂ))) (Set.Iic 0) := by
    intro y hy
    simp only [g, Set.mem_Iic] at hy ⊢
    rw [abs_of_nonpos hy]
    push_cast
    ring_nf
  have hg_Ioi : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -(a : ℂ)) (by simp [ha]) 0).congr_fun hg_Ioi_eq.symm measurableSet_Ioi
  have hg_Iic : IntegrableOn g (Set.Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := (a : ℂ)) (by simp [ha]) 0).congr_fun hg_Iic_eq.symm measurableSet_Iic
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hg_Iic.union hg_Ioi
  have hFg : ∀ w : ℝ, 𝓕 g w = ((2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_eq']
    let F : ℝ → ℂ := fun y => Complex.exp ((↑(-2 * Real.pi * (y * w)) * Complex.I)) • g y
    have hF_Ioi_eq : Set.EqOn F (fun y => Complex.exp ((-(a : ℂ) - (2 * Real.pi * w : ℝ) * Complex.I) * (y : ℂ))) (Set.Ioi 0) := by
      intro y hy
      simp only [F, smul_eq_mul, hg_Ioi_eq hy, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hF_Iic_eq : Set.EqOn F (fun y => Complex.exp (((a : ℂ) - (2 * Real.pi * w : ℝ) * Complex.I) * (y : ℂ))) (Set.Iic 0) := by
      intro y hy
      simp only [F, smul_eq_mul, hg_Iic_eq hy, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hre1 : (-(a : ℂ) - (2 * Real.pi * w : ℝ) * Complex.I).re < 0 := by simp [ha]
    have hre2 : 0 < ((a : ℂ) - (2 * Real.pi * w : ℝ) * Complex.I).re := by simp [ha]
    have hF_Ioi : IntegrableOn F (Set.Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi hre1 0).congr_fun hF_Ioi_eq.symm measurableSet_Ioi
    have hF_Iic : IntegrableOn F (Set.Iic 0) :=
      (integrableOn_exp_mul_complex_Iic hre2 0).congr_fun hF_Iic_eq.symm measurableSet_Iic
    have hsplit : ∫ y : ℝ, F y = (∫ y in Set.Iic 0, F y) + (∫ y in Set.Ioi 0, F y) := by
      rw [← MeasureTheory.setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hF_Iic hF_Ioi]
    have hinner : (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ y w) * Complex.I) • g y) = F := by
      ext y; simp [F, mul_comm]
    rw [hinner, hsplit]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic hF_Iic_eq,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hF_Ioi_eq,
      integral_exp_mul_complex_Iic hre2 0, integral_exp_mul_complex_Ioi hre1 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hd1 : (a : ℂ) - 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hd2 : -(a : ℂ) - 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hd3 : (a : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 ≠ 0 := by
      exact_mod_cast (show a ^ 2 + (2 * Real.pi * w) ^ 2 ≠ 0 by positivity)
    push_cast
    rw [div_add_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
    linear_combination -(2 * (a : ℂ) * (2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2) * Complex.I_sq
  have hFg_int : Integrable (𝓕 g) := by
    have hreal : Integrable (fun w : ℝ => 2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2)) := by
      have hcomp := (integrable_inv_sq_add a ha).comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
      have hmul := hcomp.const_mul (2 * a)
      refine hmul.congr (Filter.Eventually.of_forall fun w => by simp [div_eq_mul_inv])
    have hcpx : Integrable (fun w : ℝ => ((2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ)) :=
      hreal.ofReal
    exact hcpx.congr (Filter.Eventually.of_forall fun w => (hFg w).symm)
  have hinv := congr_fun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) s
  have hinv_re := congr_arg Complex.re hinv
  have hgs_re : (g s).re = Real.exp (-a * s) := by
    simp only [g, abs_of_nonneg hs]
    rw [show -(a : ℂ) * (s : ℂ) = ((-a * s : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
  rw [hgs_re] at hinv_re
  have hFInv_eq : 𝓕⁻ (𝓕 g) s =
      ∫ w : ℝ, Complex.exp (↑(2 * Real.pi * (w * s)) * Complex.I) *
        ((2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := by
    change VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) (𝓕 g) s = _
    rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [hFg w]
    simp only [LinearMap.neg_apply, innerₗ_apply_apply, smul_eq_mul, mul_neg,
      RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  rw [hFInv_eq] at hinv_re
  have hint_cpx : Integrable (fun w : ℝ => Complex.exp (↑(2 * Real.pi * (w * s)) * Complex.I) *
      ((2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ)) := by
    refine hFg_int.norm.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.mul continuous_const))).mul
          continuous_const)).mul
        (Complex.continuous_ofReal.comp (continuous_const.div
          (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
          (fun w => (show (0 : ℝ) < a ^ 2 + (2 * Real.pi * w) ^ 2 by positivity).ne')))
    · filter_upwards with w
      rw [hFg w, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre_int := integral_re hint_cpx
  simp only [RCLike.re_to_complex] at hre_int
  rw [← hre_int] at hinv_re
  have hre_simp : (fun w : ℝ => (Complex.exp (↑(2 * Real.pi * (w * s)) * Complex.I) *
      ((2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ)).re) =
      fun w => Real.cos (s * (2 * Real.pi * w)) * (2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2)) := by
    ext w
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    congr 2; ring
  rw [hre_simp] at hinv_re
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ => Real.cos (s * t) * (2 * a / (a ^ 2 + t ^ 2))) (2 * Real.pi)
  rw [abs_of_pos (show 0 < (2 * Real.pi)⁻¹ by positivity), smul_eq_mul] at hsub
  have hfull : ∫ t : ℝ, Real.cos (s * t) * (2 * a / (a ^ 2 + t ^ 2)) =
      2 * Real.pi * Real.exp (-a * s) := by
    rw [hinv_re] at hsub
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi] at hsub ⊢
    linarith
  let h : ℝ → ℝ := fun t => Real.cos (s * t) * (2 * a / (a ^ 2 + t ^ 2))
  have hh_int : Integrable h := by
    refine ((integrable_inv_sq_add a ha).const_mul (2 * a)).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.div (continuous_const.add (continuous_pow 2))
          (fun t => (show (0 : ℝ) < a ^ 2 + t ^ 2 by positivity).ne'))
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ 2 * a / (a ^ 2 + t ^ 2) by positivity)]
      have hcos : |Real.cos (s * t)| ≤ 1 := Real.abs_cos_le_one _
      calc |Real.cos (s * t)| * (2 * a / (a ^ 2 + t ^ 2))
          ≤ 1 * (2 * a / (a ^ 2 + t ^ 2)) := mul_le_mul_of_nonneg_right hcos (by positivity)
        _ = 2 * a * (a ^ 2 + t ^ 2)⁻¹ := by ring
  have hh_even : ∀ t, h (-t) = h t := by
    intro t; simp only [h, mul_neg, Real.cos_neg, neg_sq]
  have hsplit_h : ∫ t : ℝ, h t = (∫ t in Set.Iic 0, h t) + (∫ t in Set.Ioi 0, h t) := by
    rw [← MeasureTheory.setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hh_int.integrableOn hh_int.integrableOn]
  have hIic_eq_Ioi : ∫ t in Set.Iic (0 : ℝ), h t = ∫ t in Set.Ioi (0 : ℝ), h t := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) h
    simp only [neg_zero] at hneg
    rw [← hneg]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => hh_even t)
  have hIoi_h : ∫ t in Set.Ioi (0 : ℝ), h t = Real.pi * Real.exp (-a * s) := by
    have : 2 * ∫ t in Set.Ioi (0 : ℝ), h t = 2 * Real.pi * Real.exp (-a * s) := by
      linarith [hfull, hsplit_h, hIic_eq_Ioi]
    linarith
  have hrel : Set.EqOn (fun t => Real.cos (s * t) / (1 + c ^ 2 * t ^ 2))
      (fun t => (1 / (2 * c)) * h t) (Set.Ioi 0) := by
    intro t _
    simp only [h, a]
    have hc0 : c ≠ 0 := hc.ne'
    have hden : 1 + c ^ 2 * t ^ 2 ≠ 0 := by positivity
    field_simp [hc0, hden]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hrel,
    MeasureTheory.integral_const_mul, hIoi_h]
  simp only [a]
  field_simp [hc.ne']

private lemma integral_cos_Ioo (t : ℝ) (ht : 0 < t) :
    ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * t) = Real.sin t / t := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => Real.sin (s * t) / t) (Real.cos (s * t)) s := by
    intro s _
    have h1 : HasDerivAt (fun s => s * t) t s := by simpa using (hasDerivAt_id s).mul_const t
    have h2 := (h1.sin).div_const t
    refine h2.congr_deriv ?_
    have ht0 : t ≠ 0 := ht.ne'
    field_simp [ht0]
  have hint : IntervalIntegrable (fun s => Real.cos (s * t)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma integral_sin_div_mul_one_add_sq (c : ℝ) (hc : 0 < c) :
    (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), Real.sin t / (t * (1 + c ^ 2 * t ^ 2)) =
      1 - Real.exp (-1 / c) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let K : ℝ → ℝ → ℝ := fun s t => Real.cos (s * t) / (1 + c ^ 2 * t ^ 2)
  have hK_int : Integrable (Function.uncurry K) (μ.prod ν) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrableOn_const (by simp)
    have h2 : Integrable (fun t : ℝ => (1 + c ^ 2 * t ^ 2)⁻¹) ν :=
      (integrable_inv_one_add_mul_sq c hc).integrableOn
    refine (Integrable.mul_prod h1 h2).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      change Continuous fun p : ℝ × ℝ => Real.cos (p.1 * p.2) / (1 + c ^ 2 * p.2 ^ 2)
      exact (Real.continuous_cos.comp (continuous_fst.mul continuous_snd)).div
        (continuous_const.add (continuous_const.mul (continuous_snd.pow 2)))
        (fun p => (show (0 : ℝ) < 1 + c ^ 2 * p.2 ^ 2 by positivity).ne')
    · filter_upwards with ⟨s, t⟩
      simp only [Function.uncurry_apply_pair, K, Real.norm_eq_abs, abs_div,
        abs_of_pos (show 0 < 1 + c ^ 2 * t ^ 2 by positivity), one_mul]
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hLHS : ∫ s, (∫ t, K s t ∂ν) ∂μ = (Real.pi / 2) * (1 - Real.exp (-1 / c)) := by
    have heq : Set.EqOn (fun s => ∫ t in Set.Ioi (0 : ℝ), K s t)
        (fun s => Real.pi / (2 * c) * Real.exp (-s / c)) (Set.Ioo 0 1) := by
      intro s hs
      exact integral_cos_div_one_add_sq c s hc (le_of_lt hs.1)
    change ∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioi (0 : ℝ), K s t = _
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => -(Real.pi / 2) * Real.exp (-s / c))
          (Real.pi / (2 * c) * Real.exp (-s / c)) s := by
      intro s _
      have h1 : HasDerivAt (fun s => -s / c) (-1 / c) s := by
        simpa using ((hasDerivAt_id s).neg).div_const c
      have h2 := (h1.exp).const_mul (-(Real.pi / 2))
      refine h2.congr_deriv ?_
      have hc0 : c ≠ 0 := hc.ne'
      field_simp [hc0]
    have hint : IntervalIntegrable (fun s => Real.pi / (2 * c) * Real.exp (-s / c)) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp; ring
  have hRHS : ∫ t, (∫ s, K s t ∂μ) ∂ν = ∫ t in Set.Ioi (0 : ℝ), Real.sin t / (t * (1 + c ^ 2 * t ^ 2)) := by
    change ∫ t in Set.Ioi (0 : ℝ), (∫ s in Set.Ioo (0 : ℝ) 1, K s t) = _
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [K, MeasureTheory.integral_div, integral_cos_Ioo t ht, div_div]
  rw [hLHS, hRHS] at hswap
  rw [← hswap]
  field_simp [Real.pi_ne_zero]

private noncomputable def I (n : ℕ) (x : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
    Real.sin t / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
      Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t))

private lemma hasSum_cos_arctan (x t r : ℝ) (hr : |r| < 1) :
    HasSum (fun n : ℕ => r ^ n * (Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t)) /
      Real.sqrt (1 + t ^ 2 * x ^ 2)))
      ((1 / (1 - r)) * (1 / (1 + (((1 + r) / (1 - r)) * x) ^ 2 * t ^ 2))) := by
  set θ : ℝ := Real.arctan (x * t)
  set D : ℝ := Real.sqrt (1 + t ^ 2 * x ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hD_eq : D = Real.sqrt (1 + (x * t) ^ 2) := by
    simp only [D]; congr 1; ring
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hz_val : z * (D : ℂ) = (1 : ℂ) + (x * t : ℝ) * Complex.I := by
    apply Complex.ext
    · simp only [z, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re, Complex.one_re,
        Complex.I_re, Complex.I_im, mul_one, add_zero]
      rw [hD_eq, Real.cos_arctan]
      field_simp [(Real.sqrt_pos.mpr (show 0 < 1 + (x * t) ^ 2 by positivity)).ne']
    · simp only [z, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, Complex.add_im, Complex.one_im,
        Complex.I_re, Complex.I_im, mul_one, zero_add]
      rw [hD_eq, Real.sin_arctan]
      field_simp [(Real.sqrt_pos.mpr (show 0 < 1 + (x * t) ^ 2 by positivity)).ne']
  have hz_inv_val : z⁻¹ * (D : ℂ) = (1 : ℂ) - (x * t : ℝ) * Complex.I := by
    have hzinv : z⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_neg]; congr 1; ring
    apply Complex.ext
    · simp only [hzinv, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re, Complex.one_re,
        Complex.I_re, Complex.I_im, mul_one, Real.cos_neg]
      rw [hD_eq, Real.cos_arctan]
      field_simp [(Real.sqrt_pos.mpr (show 0 < 1 + (x * t) ^ 2 by positivity)).ne']
    · simp only [hzinv, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, Complex.sub_im, Complex.one_im,
        Complex.I_re, Complex.I_im, mul_one, zero_sub, Real.sin_neg]
      rw [hD_eq, Real.sin_arctan]
      field_simp [(Real.sqrt_pos.mpr (show 0 < 1 + (x * t) ^ 2 by positivity)).ne']
      ring
  have hnorm_lt : ‖(r : ℂ) * z ^ 2‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz_norm, one_pow, mul_one]
    exact hr
  have hgeom := hasSum_geometric_of_norm_lt_one hnorm_lt
  have hmul := hgeom.mul_left (z / (D : ℂ))
  have hre := Complex.reCLM.hasSum hmul
  have h1mr : 0 < 1 - r := by linarith [(abs_lt.mp hr).2]
  have hden_ne : (1 - r : ℂ) - ((1 + r) * x * t : ℝ) * Complex.I ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hterm : ∀ n : ℕ,
      Complex.reCLM ((z / (D : ℂ)) * ((r : ℂ) * z ^ 2) ^ n) =
      r ^ n * (Real.cos ((1 + 2 * (n : ℝ)) * θ) / D) := by
    intro n
    have hzpow : z * (z ^ 2) ^ n = Complex.exp ((((1 + 2 * (n : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← pow_mul, ← pow_succ']
      simp only [z, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have heq : (z / (D : ℂ)) * ((r : ℂ) * z ^ 2) ^ n =
        ((r ^ n / D : ℝ) : ℂ) * Complex.exp ((((1 + 2 * (n : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_pow, ← hzpow]
      push_cast; ring
    rw [Complex.reCLM_apply, heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    ring
  have hsum_cpx : (z / (D : ℂ)) * (1 - (r : ℂ) * z ^ 2)⁻¹ =
      ((1 - r : ℂ) - ((1 + r) * x * t : ℝ) * Complex.I)⁻¹ := by
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hsub : (D : ℂ) * (z⁻¹ - (r : ℂ) * z) = (1 - r : ℂ) - ((1 + r) * x * t : ℝ) * Complex.I := by
      calc (D : ℂ) * (z⁻¹ - (r : ℂ) * z)
          = (z⁻¹ * (D : ℂ)) - (r : ℂ) * (z * (D : ℂ)) := by ring
        _ = (1 - (x * t : ℝ) * Complex.I) - (r : ℂ) * (1 + (x * t : ℝ) * Complex.I) := by
            rw [hz_inv_val, hz_val]
        _ = (1 - r : ℂ) - ((1 + r) * x * t : ℝ) * Complex.I := by push_cast; ring
    have h1mz : 1 - (r : ℂ) * z ^ 2 ≠ 0 := by
      intro h
      have : (D : ℂ) * (z⁻¹ - (r : ℂ) * z) = 0 := by
        have h' : z⁻¹ - (r : ℂ) * z = z⁻¹ * (1 - (r : ℂ) * z ^ 2) := by field_simp [hz0]
        rw [h', h, mul_zero, mul_zero]
      rw [hsub] at this; exact hden_ne this
    rw [← hsub]
    field_simp [hz0, hD0, h1mz, hden_ne]
  have hsum_re : Complex.reCLM ((z / (D : ℂ)) * (1 - (r : ℂ) * z ^ 2)⁻¹) =
      (1 / (1 - r)) * (1 / (1 + (((1 + r) / (1 - r)) * x) ^ 2 * t ^ 2)) := by
    rw [Complex.reCLM_apply, hsum_cpx, Complex.inv_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
      Complex.normSq_apply, Complex.sub_im, Complex.one_im, Complex.mul_im, mul_one, zero_sub,
      add_zero]
    have hden1 : (1 - r) ^ 2 + ((1 + r) * x * t) ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + ((1 + r) / (1 - r) * x) ^ 2 * t ^ 2 ≠ 0 := by positivity
    field_simp [h1mr.ne', hden1, hden2]
  simpa only [hterm, hsum_re] using hre

private lemma integrable_sin_envelope (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => min 1 (1 / t) / Real.sqrt (1 + t ^ 2 * x ^ 2)) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro ht; by_cases h : t < 1 <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr (by linarith)]
    · rintro (⟨ht, _⟩ | ht) <;> linarith
  rw [hsplit]
  apply IntegrableOn.union
  · refine (integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤) (C := (1 : ℝ))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      have ht0 : t ≠ 0 := ht.1.ne'
      have hpos : 0 < 1 + t ^ 2 * x ^ 2 := by positivity
      have hsqrt_cont : ContinuousAt (fun u : ℝ => Real.sqrt (1 + u ^ 2 * x ^ 2)) t :=
        Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const))
      exact (continuousAt_const.min (continuousAt_const.div continuousAt_id ht0)).div
        hsqrt_cont (Real.sqrt_pos.mpr hpos).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min zero_le_one (by positivity)) (Real.sqrt_nonneg _))]
      have h1 : min 1 (1 / t) ≤ 1 := min_le_left _ _
      have h2 : 1 ≤ Real.sqrt (1 + t ^ 2 * x ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg (t * x)]
      exact (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (le_trans h1 h2)
  · have hrpow : IntegrableOn (fun t : ℝ => (1 / x) * t ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (1 / x)
    have hrpow_Ici : IntegrableOn (fun t : ℝ => (1 / x) * t ^ (-2 : ℝ)) (Set.Ici 1) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hrpow
    refine hrpow_Ici.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
      intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have hpos : 0 < 1 + t ^ 2 * x ^ 2 := by positivity
      have hsqrt_cont : ContinuousAt (fun u : ℝ => Real.sqrt (1 + u ^ 2 * x ^ 2)) t :=
        Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const))
      exact (continuousAt_const.min (continuousAt_const.div continuousAt_id ht0)).div
        hsqrt_cont (Real.sqrt_pos.mpr hpos).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht1 : 1 ≤ t := ht
      have ht0 : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min zero_le_one (by positivity)) (Real.sqrt_nonneg _))]
      have h1 : min 1 (1 / t) ≤ 1 / t := min_le_right _ _
      have h2 : t * x ≤ Real.sqrt (1 + t ^ 2 * x ^ 2) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
      calc min 1 (1 / t) / Real.sqrt (1 + t ^ 2 * x ^ 2)
          ≤ (1 / t) / (t * x) := by
            gcongr
        _ = (1 / x) * t ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
            field_simp [hx.ne', ht0.ne']

private lemma hasSum_one_sub_I (x r : ℝ) (hx : 0 < x) (hr : |r| < 1) :
    HasSum (fun n : ℕ => r ^ n * (1 - I n x))
      ((1 / (1 - r)) * Real.exp (-(1 / x) * ((1 - r) / (1 + r)))) := by
  have h1mr : 0 < 1 - r := by linarith [(abs_lt.mp hr).2]
  have h1pr : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  let c : ℝ := ((1 + r) / (1 - r)) * x
  have hc : 0 < c := by positivity
  let env : ℝ → ℝ := fun t => min 1 (1 / t) / Real.sqrt (1 + t ^ 2 * x ^ 2)
  have henv_int : IntegrableOn env (Set.Ioi 0) := integrable_sin_envelope x hx
  let F : ℕ → ℝ → ℝ := fun n t =>
    r ^ n * (Real.sin t / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
      Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t)))
  let f : ℝ → ℝ := fun t =>
    (1 / (1 - r)) * (Real.sin t / (t * (1 + c ^ 2 * t ^ 2)))
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    have hD0 : Real.sqrt (1 + t ^ 2 * x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsqrt_cont : ContinuousAt (fun u : ℝ => Real.sqrt (1 + u ^ 2 * x ^ 2)) t :=
      Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const))
    exact continuousAt_const.mul
      ((Real.continuous_sin.continuousAt.div
        (continuousAt_id.mul hsqrt_cont) (mul_ne_zero ht0 hD0)).mul
        (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul
          (Real.continuous_arctan.continuousAt.comp (continuousAt_const.mul continuousAt_id)))))
  have hbound : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖F n t‖ ≤ |r| ^ n * env t := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hD0 : 0 < Real.sqrt (1 + t ^ 2 * x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    simp only [F, env, Real.norm_eq_abs, abs_mul, abs_pow, abs_div,
      abs_of_pos ht0, abs_of_pos hD0]
    have hsin_le_min : |Real.sin t| / t ≤ min 1 (1 / t) := by
      refine le_min ?_ ?_
      · rw [div_le_one ht0]; exact (Real.abs_sin_le_abs).trans (by rw [abs_of_pos ht0])
      · gcongr; exact Real.abs_sin_le_one t
    have hcos_le : |Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t))| ≤ 1 := Real.abs_cos_le_one _
    calc |r| ^ n * (|Real.sin t| / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
            |Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t))|)
        ≤ |r| ^ n * (|Real.sin t| / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) * 1) := by gcongr
      _ = |r| ^ n * ((|Real.sin t| / t) / Real.sqrt (1 + t ^ 2 * x ^ 2)) := by ring
      _ ≤ |r| ^ n * (min 1 (1 / t) / Real.sqrt (1 + t ^ 2 * x ^ 2)) := by gcongr
  have hbound_sum : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Summable fun n => |r| ^ n * env t :=
    Filter.Eventually.of_forall fun t => (summable_geometric_of_lt_one (abs_nonneg r) hr).mul_right (env t)
  have hbound_int : Integrable (fun t => ∑' n, |r| ^ n * env t) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have heq : (fun t => ∑' n, |r| ^ n * env t) = fun t => (1 - |r|)⁻¹ * env t := by
      ext t
      rw [tsum_mul_right, tsum_geometric_of_lt_one (abs_nonneg r) hr]
    rw [heq]
    exact henv_int.const_mul (1 - |r|)⁻¹
  have hlim : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), HasSum (fun n => F n t) (f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    have h1 := (hasSum_cos_arctan x t r hr).mul_left (Real.sin t / t)
    have hfun : (fun n : ℕ => Real.sin t / t * (r ^ n * (Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t)) /
        Real.sqrt (1 + t ^ 2 * x ^ 2)))) = fun n => F n t := by
      ext n; simp only [F]; ring
    have hval : Real.sin t / t * (1 / (1 - r) * (1 / (1 + ((1 + r) / (1 - r) * x) ^ 2 * t ^ 2))) = f t := by
      simp only [f, c]
      have hden : 1 + ((1 + r) / (1 - r) * x) ^ 2 * t ^ 2 ≠ 0 := by positivity
      field_simp [ht0, h1mr.ne', hden]
    rwa [hfun, hval] at h1
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n t => |r| ^ n * env t) hF_meas hbound hbound_sum hbound_int hlim
  have hdom_mul := hdom.mul_left (2 / Real.pi)
  have hI_sum : HasSum (fun n : ℕ => r ^ n * I n x)
      ((1 / (1 - r)) * (1 - Real.exp (-1 / c))) := by
    have hfun : (fun n : ℕ => 2 / Real.pi * ∫ a in Set.Ioi (0 : ℝ), F n a) =
        fun n => r ^ n * I n x := by
      ext n
      simp only [F, I, MeasureTheory.integral_const_mul]
      ring
    have hval : 2 / Real.pi * ∫ a in Set.Ioi (0 : ℝ), f a = (1 / (1 - r)) * (1 - Real.exp (-1 / c)) := by
      simp only [f, MeasureTheory.integral_const_mul]
      rw [← mul_assoc, mul_comm (2 / Real.pi) (1 / (1 - r)), mul_assoc,
        integral_sin_div_mul_one_add_sq c hc]
    rwa [hfun, hval] at hdom_mul
  have hgeom_r : HasSum (fun n : ℕ => r ^ n * (1 : ℝ)) (1 / (1 - r)) := by
    simpa [one_div] using hasSum_geometric_of_abs_lt_one hr
  have hsub := hgeom_r.sub hI_sum
  have hfun_sub : (fun n : ℕ => r ^ n * 1 - r ^ n * I n x) = fun n => r ^ n * (1 - I n x) := by
    ext n; ring
  have hval_sub : 1 / (1 - r) - 1 / (1 - r) * (1 - Real.exp (-1 / c)) =
      (1 / (1 - r)) * Real.exp (-(1 / x) * ((1 - r) / (1 + r))) := by
    have hexp : -1 / c = -(1 / x) * ((1 - r) / (1 + r)) := by
      simp only [c]; field_simp [hx.ne', h1mr.ne', h1pr.ne']
    rw [hexp]; ring
  rwa [hfun_sub, hval_sub] at hsub

private lemma I_abs_bound (x : ℝ) (hx : 0 < x) :
    ∃ C : ℝ, ∀ n : ℕ, |1 - I n x| ≤ C := by
  let env : ℝ → ℝ := fun t => min 1 (1 / t) / Real.sqrt (1 + t ^ 2 * x ^ 2)
  have henv_int : IntegrableOn env (Set.Ioi 0) := integrable_sin_envelope x hx
  refine ⟨1 + (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), env t, fun n => ?_⟩
  have hI_le : |I n x| ≤ (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), env t := by
    simp only [I, abs_mul, abs_of_pos (show 0 < 2 / Real.pi by positivity)]
    gcongr
    calc |∫ t in Set.Ioi (0 : ℝ), Real.sin t / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
            Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t))|
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Real.sin t / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
            Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t))‖ := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (f := fun t => Real.sin t / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
              Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t)))
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), env t := by
          have hbound_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
              ‖Real.sin t / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
                Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t))‖ ≤ env t := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := ht
            have hD0 : 0 < Real.sqrt (1 + t ^ 2 * x ^ 2) := Real.sqrt_pos.mpr (by positivity)
            simp only [env, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht0, abs_of_pos hD0]
            have hsin_le_min : |Real.sin t| / t ≤ min 1 (1 / t) := by
              refine le_min ?_ ?_
              · rw [div_le_one ht0]; exact (Real.abs_sin_le_abs).trans (by rw [abs_of_pos ht0])
              · gcongr; exact Real.abs_sin_le_one t
            calc |Real.sin t| / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
                    |Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t))|
                ≤ |Real.sin t| / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) * 1 := by
                  gcongr; exact Real.abs_cos_le_one _
              _ = (|Real.sin t| / t) / Real.sqrt (1 + t ^ 2 * x ^ 2) := by ring
              _ ≤ min 1 (1 / t) / Real.sqrt (1 + t ^ 2 * x ^ 2) := by gcongr
          refine MeasureTheory.integral_mono_ae ?_ henv_int hbound_ae
          refine henv_int.mono' ?_ ?_
          · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).norm
            intro t ht
            refine ContinuousAt.continuousWithinAt ?_
            have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
            have hD0 : Real.sqrt (1 + t ^ 2 * x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hsqrt_cont : ContinuousAt (fun u : ℝ => Real.sqrt (1 + u ^ 2 * x ^ 2)) t :=
              Real.continuous_sqrt.continuousAt.comp
                (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const))
            exact (Real.continuous_sin.continuousAt.div
              (continuousAt_id.mul hsqrt_cont) (mul_ne_zero ht0 hD0)).mul
              (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul
                (Real.continuous_arctan.continuousAt.comp (continuousAt_const.mul continuousAt_id))))
          · filter_upwards [hbound_ae] with t ht
            simpa only [norm_norm] using ht
  calc |1 - I n x| ≤ |1| + |I n x| := abs_sub 1 (I n x)
    _ ≤ 1 + (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), env t := by norm_num; linarith

/-! ### Exact sum-of-squares representation for `1 - I n x` -/

private noncomputable def A (a b : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (min a b + 1),
    (-1 : ℝ) ^ j * ((a.factorial * b.factorial : ℕ) : ℝ) /
      ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ) * t ^ (a + b - 2 * j)

private lemma A_comm (a b : ℕ) (t : ℝ) : A a b t = A b a t := by
  simp only [A, min_comm a b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.mul_comm a.factorial b.factorial, add_comm a b]
  congr 2; push_cast; ring

private lemma A_zero_left (b : ℕ) (t : ℝ) : A 0 b t = t ^ b := by
  simp only [A, Nat.zero_min, zero_add, Finset.range_one, Finset.sum_singleton,
    pow_zero, one_mul, Nat.factorial_zero, Nat.sub_zero, mul_zero, zero_add]
  have hf : (b.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hf]

private lemma A_zero_right (a : ℕ) (t : ℝ) : A a 0 t = t ^ a := by
  rw [A_comm, A_zero_left]

private lemma A_at_zero (a b : ℕ) :
    A a b 0 = if a = b then (-1 : ℝ) ^ a * (a.factorial : ℝ) else 0 := by
  simp only [A]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, min_self, Finset.sum_eq_single a]
    · simp only [Nat.sub_self, Nat.factorial_zero, mul_one, show a + a - 2 * a = 0 by omega, pow_zero]
      have hfac : (a.factorial : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hfac]
    · intro j hj hja
      have hlt : j < a := by
        have := Finset.mem_range.mp hj; omega
      have hne : a + a - 2 * j ≠ 0 := by omega
      rw [zero_pow hne, mul_zero]
    · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
  · rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro j hj
    have hjle : j ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : a + b - 2 * j ≠ 0 := by omega
    rw [zero_pow hne, mul_zero]

private lemma A_recurrence (a b : ℕ) (t : ℝ) :
    A (a + 1) b t + (b : ℝ) * A a (b - 1) t = t * A a b t := by
  rcases b with _ | b
  · simp [A_zero_right, pow_succ']
  · simp only [Nat.add_sub_cancel]
    have hshift :
        ((b + 1 : ℕ) : ℝ) * A a b t =
          ∑ j ∈ Finset.range (min a b + 1),
            (-1 : ℝ) ^ j * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
              ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ) * t ^ (a + b - 2 * j) := by
      simp only [A, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.factorial_succ b]
      push_cast; ring
    rw [hshift]
    have hmin_eq : min (a + 1) (b + 1) = min a b + 1 := Nat.succ_min_succ a b
    simp only [A, hmin_eq, Finset.mul_sum]
    have h0 :
        (-1 : ℝ) ^ 0 * (((a + 1).factorial * (b + 1).factorial : ℕ) : ℝ) /
          (((0 : ℕ).factorial * (a + 1 - 0).factorial * (b + 1 - 0).factorial : ℕ) : ℝ) * t ^ (a + 1 + (b + 1) - 2 * 0) =
        t * ((-1 : ℝ) ^ 0 * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
          (((0 : ℕ).factorial * (a - 0).factorial * (b + 1 - 0).factorial : ℕ) : ℝ) * t ^ (a + (b + 1) - 2 * 0)) := by
      simp only [pow_zero, Nat.factorial_zero, Nat.sub_zero, one_mul, mul_zero,
        show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, pow_succ']
      have hf1 : ((a + 1).factorial : ℝ) ≠ 0 := by positivity
      have hf2 : (a.factorial : ℝ) ≠ 0 := by positivity
      have hf3 : ((b + 1).factorial : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hf1, hf2, hf3]
    have hterm_eq : ∀ k : ℕ, k < a → k ≤ b →
        (-1 : ℝ) ^ (k + 1) * (((a + 1).factorial * (b + 1).factorial : ℕ) : ℝ) /
            (((k + 1).factorial * (a + 1 - (k + 1)).factorial * (b + 1 - (k + 1)).factorial : ℕ) : ℝ) *
              t ^ (a + 1 + (b + 1) - 2 * (k + 1)) +
          (-1 : ℝ) ^ k * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
            ((k.factorial * (a - k).factorial * (b - k).factorial : ℕ) : ℝ) * t ^ (a + b - 2 * k) =
        t * ((-1 : ℝ) ^ (k + 1) * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
            (((k + 1).factorial * (a - (k + 1)).factorial * (b + 1 - (k + 1)).factorial : ℕ) : ℝ) *
              t ^ (a + (b + 1) - 2 * (k + 1))) := by
      intro k hka hkb
      have hexp1 : a + 1 + (b + 1) - 2 * (k + 1) = a + b - 2 * k := by omega
      have hexp2 : a + (b + 1) - 2 * (k + 1) + 1 = a + b - 2 * k := by omega
      rw [hexp1, show t * ((-1 : ℝ) ^ (k + 1) * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
            (((k + 1).factorial * (a - (k + 1)).factorial * (b + 1 - (k + 1)).factorial : ℕ) : ℝ) *
              t ^ (a + (b + 1) - 2 * (k + 1))) =
          (-1 : ℝ) ^ (k + 1) * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
            (((k + 1).factorial * (a - (k + 1)).factorial * (b + 1 - (k + 1)).factorial : ℕ) : ℝ) *
              t ^ (a + b - 2 * k) by rw [← hexp2, pow_succ']; ring]
      rw [show a + 1 - (k + 1) = a - k by omega, show b + 1 - (k + 1) = b - k by omega]
      have hfac_ak : (a - k).factorial = (a - k) * (a - (k + 1)).factorial := by
        rw [show a - k = (a - (k + 1)) + 1 by omega, Nat.factorial_succ]
      rw [Nat.factorial_succ a, Nat.factorial_succ k, hfac_ak, pow_succ]
      have hfk : (k.factorial : ℝ) ≠ 0 := by positivity
      have hfak : ((a - (k + 1)).factorial : ℝ) ≠ 0 := by positivity
      have hfbk : ((b - k).factorial : ℝ) ≠ 0 := by positivity
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hak : (a : ℝ) - (k : ℝ) ≠ 0 := by
        have : (k : ℝ) < (a : ℝ) := by exact_mod_cast hka
        linarith
      push_cast [show k ≤ a by omega]
      field_simp [hfk, hfak, hfbk, hk1, hak]
      ring
    by_cases hle : a ≤ b
    · have hm1 : min a b = a := Nat.min_eq_left hle
      have hm2 : min a (b + 1) = a := Nat.min_eq_left (by omega)
      simp only [hm1, hm2]
      rw [Finset.sum_range_succ' (fun j => (-1 : ℝ) ^ j * (((a + 1).factorial * (b + 1).factorial : ℕ) : ℝ) /
          ((j.factorial * (a + 1 - j).factorial * (b + 1 - j).factorial : ℕ) : ℝ) * t ^ (a + 1 + (b + 1) - 2 * j)) (a + 1)]
      rw [Finset.sum_range_succ (fun k => (-1 : ℝ) ^ (k + 1) * (((a + 1).factorial * (b + 1).factorial : ℕ) : ℝ) /
          (((k + 1).factorial * (a + 1 - (k + 1)).factorial * (b + 1 - (k + 1)).factorial : ℕ) : ℝ) *
            t ^ (a + 1 + (b + 1) - 2 * (k + 1))) a]
      rw [Finset.sum_range_succ (fun k => (-1 : ℝ) ^ k * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
          ((k.factorial * (a - k).factorial * (b - k).factorial : ℕ) : ℝ) * t ^ (a + b - 2 * k)) a]
      rw [Finset.sum_range_succ' (fun j => t * ((-1 : ℝ) ^ j * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
          ((j.factorial * (a - j).factorial * (b + 1 - j).factorial : ℕ) : ℝ) * t ^ (a + (b + 1) - 2 * j))) a]
      have hcancel :
          (-1 : ℝ) ^ (a + 1) * (((a + 1).factorial * (b + 1).factorial : ℕ) : ℝ) /
            (((a + 1).factorial * (a + 1 - (a + 1)).factorial * (b + 1 - (a + 1)).factorial : ℕ) : ℝ) *
              t ^ (a + 1 + (b + 1) - 2 * (a + 1)) +
          (-1 : ℝ) ^ a * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
            ((a.factorial * (a - a).factorial * (b - a).factorial : ℕ) : ℝ) * t ^ (a + b - 2 * a) = 0 := by
        simp only [Nat.sub_self, Nat.factorial_zero, mul_one, show a + 1 + (b + 1) - 2 * (a + 1) = b - a by omega,
          show a + b - 2 * a = b - a by omega, show b + 1 - (a + 1) = b - a by omega, pow_succ]
        have hf1 : ((a + 1).factorial : ℝ) ≠ 0 := by positivity
        have hf2 : (a.factorial : ℝ) ≠ 0 := by positivity
        have hf3 : ((b - a).factorial : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hf1, hf2, hf3]; ring
      have hmid :
          ∑ k ∈ Finset.range a,
            ((-1 : ℝ) ^ (k + 1) * (((a + 1).factorial * (b + 1).factorial : ℕ) : ℝ) /
              (((k + 1).factorial * (a + 1 - (k + 1)).factorial * (b + 1 - (k + 1)).factorial : ℕ) : ℝ) *
                t ^ (a + 1 + (b + 1) - 2 * (k + 1)) +
            (-1 : ℝ) ^ k * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
              ((k.factorial * (a - k).factorial * (b - k).factorial : ℕ) : ℝ) * t ^ (a + b - 2 * k)) =
          ∑ k ∈ Finset.range a,
            t * ((-1 : ℝ) ^ (k + 1) * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
              (((k + 1).factorial * (a - (k + 1)).factorial * (b + 1 - (k + 1)).factorial : ℕ) : ℝ) *
                t ^ (a + (b + 1) - 2 * (k + 1))) :=
        Finset.sum_congr rfl fun k hk => hterm_eq k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega)
      rw [Finset.sum_add_distrib] at hmid
      linarith
    · have hm1 : min a b = b := Nat.min_eq_right (by omega)
      have hm2 : min a (b + 1) = b + 1 := Nat.min_eq_right (by omega)
      simp only [hm1, hm2]
      rw [Finset.sum_range_succ' (fun j => (-1 : ℝ) ^ j * (((a + 1).factorial * (b + 1).factorial : ℕ) : ℝ) /
          ((j.factorial * (a + 1 - j).factorial * (b + 1 - j).factorial : ℕ) : ℝ) * t ^ (a + 1 + (b + 1) - 2 * j)) (b + 1)]
      rw [Finset.sum_range_succ' (fun j => t * ((-1 : ℝ) ^ j * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
          ((j.factorial * (a - j).factorial * (b + 1 - j).factorial : ℕ) : ℝ) * t ^ (a + (b + 1) - 2 * j))) (b + 1)]
      have hmid :
          ∑ k ∈ Finset.range (b + 1),
            ((-1 : ℝ) ^ (k + 1) * (((a + 1).factorial * (b + 1).factorial : ℕ) : ℝ) /
              (((k + 1).factorial * (a + 1 - (k + 1)).factorial * (b + 1 - (k + 1)).factorial : ℕ) : ℝ) *
                t ^ (a + 1 + (b + 1) - 2 * (k + 1)) +
            (-1 : ℝ) ^ k * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
              ((k.factorial * (a - k).factorial * (b - k).factorial : ℕ) : ℝ) * t ^ (a + b - 2 * k)) =
          ∑ k ∈ Finset.range (b + 1),
            t * ((-1 : ℝ) ^ (k + 1) * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
              (((k + 1).factorial * (a - (k + 1)).factorial * (b + 1 - (k + 1)).factorial : ℕ) : ℝ) *
                t ^ (a + (b + 1) - 2 * (k + 1))) :=
        Finset.sum_congr rfl fun k hk => hterm_eq k (by have := Finset.mem_range.mp hk; omega) (by have := Finset.mem_range.mp hk; omega)
      rw [Finset.sum_add_distrib] at hmid
      linarith

private lemma hasDerivAt_A (a b : ℕ) (t : ℝ) :
    HasDerivAt (A a b) ((a : ℝ) * A (a - 1) b t + (b : ℝ) * A a (b - 1) t) t := by
  have hsum : HasDerivAt (A a b)
      (∑ j ∈ Finset.range (min a b + 1),
        (-1 : ℝ) ^ j * ((a.factorial * b.factorial : ℕ) : ℝ) /
          ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ) *
          (((a + b - 2 * j : ℕ) : ℝ) * t ^ (a + b - 2 * j - 1))) t := by
    unfold A
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (hasDerivAt_pow (a + b - 2 * j) t).const_mul _
  refine hsum.congr_deriv ?_
  have hsplit_sum :
      ∑ j ∈ Finset.range (min a b + 1),
        (-1 : ℝ) ^ j * ((a.factorial * b.factorial : ℕ) : ℝ) /
          ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ) *
          (((a + b - 2 * j : ℕ) : ℝ) * t ^ (a + b - 2 * j - 1)) =
      (∑ j ∈ Finset.range (min a b + 1),
        if j < a then (-1 : ℝ) ^ j * ((a.factorial * b.factorial : ℕ) : ℝ) /
          ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ) *
          (((a - j : ℕ) : ℝ) * t ^ (a + b - 2 * j - 1)) else 0) +
      (∑ j ∈ Finset.range (min a b + 1),
        if j < b then (-1 : ℝ) ^ j * ((a.factorial * b.factorial : ℕ) : ℝ) /
          ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ) *
          (((b - j : ℕ) : ℝ) * t ^ (a + b - 2 * j - 1)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : (a + b - 2 * j : ℕ) = (a - j) + (b - j) := by omega
    have hja : (if j < a then (((a - j : ℕ) : ℝ)) else 0) = ((a - j : ℕ) : ℝ) := by
      split_ifs with h
      · rfl
      · simp [show a - j = 0 by omega]
    have hjb : (if j < b then (((b - j : ℕ) : ℝ)) else 0) = ((b - j : ℕ) : ℝ) := by
      split_ifs with h
      · rfl
      · simp [show b - j = 0 by omega]
    rw [h1, Nat.cast_add, ← hja, ← hjb]
    split_ifs <;> ring
  rw [hsplit_sum]
  have hpart1 :
      (a : ℝ) * A (a - 1) b t =
      ∑ j ∈ Finset.range (min a b + 1),
        if j < a then (-1 : ℝ) ^ j * ((a.factorial * b.factorial : ℕ) : ℝ) /
          ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ) *
          (((a - j : ℕ) : ℝ) * t ^ (a + b - 2 * j - 1)) else 0 := by
    rcases a with _ | a
    · simp
    · simp only [Nat.add_sub_cancel, A, Finset.mul_sum]
      have hsub : Finset.range (min a b + 1) ⊆ Finset.range (min (a + 1) b + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [if_pos (by omega : j < a + 1)]
        have hfac : (a + 1 - j).factorial = (a + 1 - j) * (a - j).factorial := by
          rw [show a + 1 - j = (a - j) + 1 by omega, Nat.factorial_succ]
        rw [Nat.factorial_succ a, hfac, show a + 1 + b - 2 * j - 1 = a + b - 2 * j by omega]
        have hf1 : (j.factorial : ℝ) ≠ 0 := by positivity
        have hf2 : ((a - j).factorial : ℝ) ≠ 0 := by positivity
        have hf3 : ((b - j).factorial : ℝ) ≠ 0 := by positivity
        have hnz : ((a + 1 - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show a + 1 - j ≠ 0 by omega)
        push_cast; field_simp [hf1, hf2, hf3, hnz]
      · intro j hj1 hj2
        have h1 : j ≤ min (a + 1) b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
        have h2 : ¬ j ≤ min a b := by intro h; exact hj2 (Finset.mem_range.mpr (by omega))
        rw [if_neg (by omega)]
  have hpart2 :
      (b : ℝ) * A a (b - 1) t =
      ∑ j ∈ Finset.range (min a b + 1),
        if j < b then (-1 : ℝ) ^ j * ((a.factorial * b.factorial : ℕ) : ℝ) /
          ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ) *
          (((b - j : ℕ) : ℝ) * t ^ (a + b - 2 * j - 1)) else 0 := by
    rcases b with _ | b
    · simp
    · simp only [Nat.add_sub_cancel, A, Finset.mul_sum]
      have hsub : Finset.range (min a b + 1) ⊆ Finset.range (min a (b + 1) + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [if_pos (by omega : j < b + 1)]
        have hfac : (b + 1 - j).factorial = (b + 1 - j) * (b - j).factorial := by
          rw [show b + 1 - j = (b - j) + 1 by omega, Nat.factorial_succ]
        rw [Nat.factorial_succ b, hfac, show a + (b + 1) - 2 * j - 1 = a + b - 2 * j by omega]
        have hf1 : (j.factorial : ℝ) ≠ 0 := by positivity
        have hf2 : ((a - j).factorial : ℝ) ≠ 0 := by positivity
        have hf3 : ((b - j).factorial : ℝ) ≠ 0 := by positivity
        have hnz : ((b + 1 - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show b + 1 - j ≠ 0 by omega)
        push_cast; field_simp [hf1, hf2, hf3, hnz]
      · intro j hj1 hj2
        have h1 : j ≤ min a (b + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
        have h2 : ¬ j ≤ min a b := by intro h; exact hj2 (Finset.mem_range.mpr (by omega))
        rw [if_neg (by omega)]
  rw [hpart1, hpart2]

private noncomputable def R (M : ℕ) (t : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (M + 1),
    A a (M - a) t ^ 2 / ((a.factorial * (M - a).factorial : ℕ) : ℝ)

private lemma R_pos (M : ℕ) {t : ℝ} (ht : 0 < t) : 0 < R M t := by
  unfold R
  have h0 : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
  have h0_pos : 0 < A 0 (M - 0) t ^ 2 / (((0 : ℕ).factorial * (M - 0).factorial : ℕ) : ℝ) := by
    simp only [Nat.sub_zero, A_zero_left, Nat.factorial_zero, one_mul]
    positivity
  have hnn : ∀ a ∈ Finset.range (M + 1),
      0 ≤ A a (M - a) t ^ 2 / ((a.factorial * (M - a).factorial : ℕ) : ℝ) := by
    intro a _; positivity
  exact lt_of_lt_of_le h0_pos (Finset.single_le_sum hnn h0)

private lemma R_at_zero (M : ℕ) : R M 0 = if Even M then 1 else 0 := by
  unfold R
  by_cases hM : Even M
  · rw [if_pos hM]
    rcases hM with ⟨k, rfl⟩
    rw [Finset.sum_eq_single k]
    · rw [show k + k - k = k by omega, A_at_zero, if_pos rfl]
      have hf : (k.factorial : ℝ) ≠ 0 := by positivity
      push_cast; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; field_simp [hf]
    · intro a ha hak
      have hne : a ≠ k + k - a := by omega
      rw [A_at_zero, if_neg hne]; simp
    · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
  · rw [if_neg hM]
    apply Finset.sum_eq_zero
    intro a _
    have hne : a ≠ M - a := by
      intro heq
      apply hM
      refine ⟨a, by omega⟩
    rw [A_at_zero, if_neg hne]; simp

private lemma hasDerivAt_R (M : ℕ) (t : ℝ) :
    HasDerivAt (R M)
      (∑ a ∈ Finset.range (M + 1),
        2 * A a (M - a) t * ((a : ℝ) * A (a - 1) (M - a) t + ((M - a : ℕ) : ℝ) * A a (M - a - 1) t) /
          ((a.factorial * (M - a).factorial : ℕ) : ℝ)) t := by
  unfold R
  refine HasDerivAt.fun_sum fun a _ => ?_
  have h1 := ((hasDerivAt_A a (M - a) t).pow 2).div_const ((a.factorial * (M - a).factorial : ℕ) : ℝ)
  refine h1.congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

private lemma deriv_R_add (M : ℕ) (t : ℝ) :
    HasDerivAt (fun s => R (M + 1) s + R M s) (4 * t * R M t) t := by
  have h := (hasDerivAt_R (M + 1) t).add (hasDerivAt_R M t)
  refine h.congr_deriv ?_
  have h1 :
      ∑ a ∈ Finset.range (M + 2),
        2 * A a (M + 1 - a) t * ((a : ℝ) * A (a - 1) (M + 1 - a) t +
          ((M + 1 - a : ℕ) : ℝ) * A a (M + 1 - a - 1) t) /
            ((a.factorial * (M + 1 - a).factorial : ℕ) : ℝ) =
      (∑ a ∈ Finset.range (M + 1),
        2 * A (a + 1) (M - a) t * A a (M - a) t / ((a.factorial * (M - a).factorial : ℕ) : ℝ)) +
      (∑ a ∈ Finset.range (M + 1),
        2 * A a (M - a + 1) t * A a (M - a) t / ((a.factorial * (M - a).factorial : ℕ) : ℝ)) := by
    have hsplit :
        ∑ a ∈ Finset.range (M + 2),
          2 * A a (M + 1 - a) t * ((a : ℝ) * A (a - 1) (M + 1 - a) t +
            ((M + 1 - a : ℕ) : ℝ) * A a (M + 1 - a - 1) t) /
              ((a.factorial * (M + 1 - a).factorial : ℕ) : ℝ) =
        (∑ a ∈ Finset.range (M + 2),
          2 * A a (M + 1 - a) t * ((a : ℝ) * A (a - 1) (M + 1 - a) t) /
            ((a.factorial * (M + 1 - a).factorial : ℕ) : ℝ)) +
        (∑ a ∈ Finset.range (M + 2),
          2 * A a (M + 1 - a) t * (((M + 1 - a : ℕ) : ℝ) * A a (M + 1 - a - 1) t) /
            ((a.factorial * (M + 1 - a).factorial : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsplit]
    congr 1
    · rw [Finset.sum_range_succ' _ (M + 1)]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ham : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [show a + 1 - 1 = a by omega, show M + 1 - (a + 1) = M - a by omega, Nat.factorial_succ a]
      have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfa : (a.factorial : ℝ) ≠ 0 := by positivity
      have hfm : ((M - a).factorial : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [ha1, hfa, hfm]
    · rw [Finset.sum_range_succ _ (M + 1)]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ham : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsub : M + 1 - a = (M - a) + 1 := by omega
      rw [hsub, show M - a + 1 - 1 = M - a by omega, Nat.factorial_succ (M - a)]
      have hm1 : ((M - a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfa : (a.factorial : ℝ) ≠ 0 := by positivity
      have hfm : ((M - a).factorial : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hm1, hfa, hfm]
  rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [R, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hrec1 : A (a + 1) (M - a) t + ((M - a : ℕ) : ℝ) * A a (M - a - 1) t = t * A a (M - a) t :=
    A_recurrence a (M - a) t
  have hrec2 : A a (M - a + 1) t + (a : ℝ) * A (a - 1) (M - a) t = t * A a (M - a) t := by
    rw [A_comm a (M - a + 1), A_comm (a - 1) (M - a), A_comm a (M - a)]
    exact A_recurrence (M - a) a t
  have hden : ((a.factorial * (M - a).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  linear_combination 2 * A a (M - a) t * (hrec1 + hrec2)

private lemma A_sq_div_le (a b : ℕ) (t : ℝ) :
    A a b t ^ 2 / ((a.factorial * b.factorial : ℕ) : ℝ) ≤
      ((a + b + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + |t|) ^ 2) ^ (a + b) := by
  have hsum_le : |A a b t| ≤
      ((a + b + 1 : ℕ) : ℝ) * Real.sqrt ((a.factorial * b.factorial : ℕ) : ℝ) *
        (Real.sqrt 2 * (1 + |t|)) ^ (a + b) := by
    unfold A
    calc |∑ j ∈ Finset.range (min a b + 1), _|
        ≤ ∑ j ∈ Finset.range (min a b + 1),
            |(-1 : ℝ) ^ j * ((a.factorial * b.factorial : ℕ) : ℝ) /
              ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ) * t ^ (a + b - 2 * j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (min a b + 1),
            Real.sqrt ((a.factorial * b.factorial : ℕ) : ℝ) * (Real.sqrt 2 * (1 + |t|)) ^ (a + b) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjle : j ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hja : j ≤ a := le_trans hjle (min_le_left _ _)
          have hjb : j ≤ b := le_trans hjle (min_le_right _ _)
          rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_pow]
          have htp : |t| ^ (a + b - 2 * j) ≤ (1 + |t|) ^ (a + b) := by
            calc |t| ^ (a + b - 2 * j) ≤ (1 + |t|) ^ (a + b - 2 * j) :=
                  pow_le_pow_left₀ (abs_nonneg t) (by linarith) _
              _ ≤ (1 + |t|) ^ (a + b) := pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by omega)
          have hcoeff_sq : (((a.factorial * b.factorial : ℕ) : ℝ) /
              ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ)) ^ 2 ≤
              ((a.factorial * b.factorial : ℕ) : ℝ) * 2 ^ (a + b) := by
            have hca : (a.choose j : ℝ) ≤ 2 ^ a := by
              exact_mod_cast Nat.choose_le_two_pow a j
            have hcb : (b.choose j : ℝ) ≤ 2 ^ b := by
              exact_mod_cast Nat.choose_le_two_pow b j
            have hca_eq : (a.choose j : ℝ) = (a.factorial : ℝ) / ((j.factorial * (a - j).factorial : ℕ) : ℝ) := by
              rw [Nat.choose_eq_factorial_div_factorial hja]
              have hdvd : j.factorial * (a - j).factorial ∣ a.factorial := Nat.factorial_mul_factorial_dvd_factorial hja
              rw [Nat.cast_div hdvd (by positivity)]
            have hcb_eq : (b.choose j : ℝ) = (b.factorial : ℝ) / ((j.factorial * (b - j).factorial : ℕ) : ℝ) := by
              rw [Nat.choose_eq_factorial_div_factorial hjb]
              have hdvd : j.factorial * (b - j).factorial ∣ b.factorial := Nat.factorial_mul_factorial_dvd_factorial hjb
              rw [Nat.cast_div hdvd (by positivity)]
            have h1 : (1 : ℝ) ≤ ((a - j).factorial * (b - j).factorial : ℕ) := by
              exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
            have hid : (((a.factorial * b.factorial : ℕ) : ℝ) /
                ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ)) ^ 2 =
                ((a.factorial * b.factorial : ℕ) : ℝ) * (a.choose j : ℝ) * (b.choose j : ℝ) /
                  (((a - j).factorial * (b - j).factorial : ℕ) : ℝ) := by
              rw [hca_eq, hcb_eq]
              have hf1 : (j.factorial : ℝ) ≠ 0 := by positivity
              have hf2 : ((a - j).factorial : ℝ) ≠ 0 := by positivity
              have hf3 : ((b - j).factorial : ℝ) ≠ 0 := by positivity
              push_cast; field_simp [hf1, hf2, hf3]
            rw [hid]
            calc ((a.factorial * b.factorial : ℕ) : ℝ) * (a.choose j : ℝ) * (b.choose j : ℝ) /
                    (((a - j).factorial * (b - j).factorial : ℕ) : ℝ)
                ≤ ((a.factorial * b.factorial : ℕ) : ℝ) * (a.choose j : ℝ) * (b.choose j : ℝ) / 1 := by
                  gcongr
              _ ≤ ((a.factorial * b.factorial : ℕ) : ℝ) * 2 ^ a * 2 ^ b := by
                  rw [div_one]; gcongr
              _ = ((a.factorial * b.factorial : ℕ) : ℝ) * 2 ^ (a + b) := by rw [pow_add]; ring
          have hcoeff : ((a.factorial * b.factorial : ℕ) : ℝ) /
              ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ) ≤
              Real.sqrt ((a.factorial * b.factorial : ℕ) : ℝ) * (Real.sqrt 2) ^ (a + b) := by
            have hrhs_sq : (Real.sqrt ((a.factorial * b.factorial : ℕ) : ℝ) * (Real.sqrt 2) ^ (a + b)) ^ 2 =
                ((a.factorial * b.factorial : ℕ) : ℝ) * 2 ^ (a + b) := by
              rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (a + b) 2, pow_mul,
                Real.sq_sqrt (by norm_num)]
            exact (sq_le_sq₀ (by positivity) (by positivity)).mp (by rw [hrhs_sq]; exact hcoeff_sq)
          rw [mul_pow]
          calc ((a.factorial * b.factorial : ℕ) : ℝ) /
                  ((j.factorial * (a - j).factorial * (b - j).factorial : ℕ) : ℝ) * |t| ^ (a + b - 2 * j)
              ≤ (Real.sqrt ((a.factorial * b.factorial : ℕ) : ℝ) * Real.sqrt 2 ^ (a + b)) * (1 + |t|) ^ (a + b) := by
                gcongr
            _ = Real.sqrt ((a.factorial * b.factorial : ℕ) : ℝ) * (Real.sqrt 2 ^ (a + b) * (1 + |t|) ^ (a + b)) := by ring
      _ = ((min a b + 1 : ℕ) : ℝ) * (Real.sqrt ((a.factorial * b.factorial : ℕ) : ℝ) *
            (Real.sqrt 2 * (1 + |t|)) ^ (a + b)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((a + b + 1 : ℕ) : ℝ) * Real.sqrt ((a.factorial * b.factorial : ℕ) : ℝ) *
            (Real.sqrt 2 * (1 + |t|)) ^ (a + b) := by
          rw [← mul_assoc]
          gcongr
          exact_mod_cast (show min a b ≤ a + b by omega)
  have hsq : A a b t ^ 2 ≤
      (((a + b + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + |t|) ^ 2) ^ (a + b)) *
        ((a.factorial * b.factorial : ℕ) : ℝ) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
    rw [sq_abs] at h1
    have h2 : (((a + b + 1 : ℕ) : ℝ) * Real.sqrt ((a.factorial * b.factorial : ℕ) : ℝ) *
        (Real.sqrt 2 * (1 + |t|)) ^ (a + b)) ^ 2 =
        (((a + b + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + |t|) ^ 2) ^ (a + b)) *
          ((a.factorial * b.factorial : ℕ) : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (a + b) 2, pow_mul,
        mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    linarith
  exact (div_le_iff₀ (by positivity)).mpr hsq

private lemma cube_le_pow (M : ℕ) : ((M + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * (4 : ℝ) ^ M := by
  rcases M with _ | M
  · norm_num
  · induction M with
    | zero => norm_num
    | succ k ih =>
      have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hstep : ((k + 3 : ℕ) : ℝ) ^ 3 ≤ 4 * ((k + 2 : ℕ) : ℝ) ^ 3 := by
        push_cast
        have : 4 * ((k : ℝ) + 2) ^ 3 - ((k : ℝ) + 3) ^ 3 =
            3 * (k : ℝ) ^ 3 + 15 * (k : ℝ) ^ 2 + 21 * (k : ℝ) + 5 := by ring
        have hpos : 0 ≤ 3 * (k : ℝ) ^ 3 + 15 * (k : ℝ) ^ 2 + 21 * (k : ℝ) + 5 := by positivity
        linarith
      calc ((k + 3 : ℕ) : ℝ) ^ 3 ≤ 4 * ((k + 2 : ℕ) : ℝ) ^ 3 := hstep
        _ ≤ 4 * (8 * (4 : ℝ) ^ (k + 1)) := by linarith
        _ = 8 * (4 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring

private lemma R_le_bound (M : ℕ) (t : ℝ) :
    |R M t| ≤ (8 * (1 + |t|) ^ 2) ^ M * 8 := by
  have hnn : 0 ≤ R M t := Finset.sum_nonneg fun a _ => by positivity
  rw [abs_of_nonneg hnn]
  have h1 : R M t ≤ ((M + 1 : ℕ) : ℝ) ^ 3 * (2 * (1 + |t|) ^ 2) ^ M := by
    unfold R
    calc ∑ a ∈ Finset.range (M + 1), A a (M - a) t ^ 2 / ((a.factorial * (M - a).factorial : ℕ) : ℝ)
        ≤ ∑ _a ∈ Finset.range (M + 1), ((M + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + |t|) ^ 2) ^ M := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ham : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have h := A_sq_div_le a (M - a) t
          rwa [show a + (M - a) = M by omega] at h
      _ = ((M + 1 : ℕ) : ℝ) ^ 3 * (2 * (1 + |t|) ^ 2) ^ M := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc R M t ≤ ((M + 1 : ℕ) : ℝ) ^ 3 * (2 * (1 + |t|) ^ 2) ^ M := h1
    _ ≤ (8 * (4 : ℝ) ^ M) * (2 * (1 + |t|) ^ 2) ^ M := by gcongr; exact cube_le_pow M
    _ = 8 * ((4 : ℝ) ^ M * (2 * (1 + |t|) ^ 2) ^ M) := by ring
    _ = 8 * (4 * (2 * (1 + |t|) ^ 2)) ^ M := by rw [← mul_pow]
    _ = (8 * (1 + |t|) ^ 2) ^ M * 8 := by ring

private lemma deriv_R_step (M : ℕ) (t : ℝ) :
    deriv (R (M + 1)) t + deriv (R M) t = 4 * t * R M t := by
  have h1 : HasDerivAt (fun s => R (M + 1) s + R M s) (deriv (R (M + 1)) t + deriv (R M) t) t :=
    (hasDerivAt_R (M + 1) t).differentiableAt.hasDerivAt.add (hasDerivAt_R M t).differentiableAt.hasDerivAt
  exact h1.unique (deriv_R_add M t)

private lemma deriv_R_le_bound (M : ℕ) (t : ℝ) :
    |deriv (R M) t| ≤ (8 * (1 + |t|) ^ 2) ^ M * (64 * (1 + |t|) ^ 3) := by
  induction M with
  | zero =>
    have hR0 : R 0 = fun _ => 1 := by ext s; simp [R, A_zero_left]
    rw [hR0, deriv_const, abs_zero]
    positivity
  | succ k ih =>
    have hadd : deriv (R (k + 1)) t + deriv (R k) t = 4 * t * R k t := deriv_R_step k t
    have hRk := R_le_bound k t
    have hbase : 8 ≤ 8 * (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
    have hpow : (8 * (1 + |t|) ^ 2) ^ k ≤ (8 * (1 + |t|) ^ 2) ^ (k + 1) / 8 := by
      rw [le_div_iff₀ (by norm_num), pow_succ]
      have hpos : 0 ≤ (8 * (1 + |t|) ^ 2) ^ k := by positivity
      exact mul_le_mul_of_nonneg_left hbase hpos
    calc |deriv (R (k + 1)) t|
        = |4 * t * R k t - deriv (R k) t| := by
            rw [show deriv (R (k + 1)) t = 4 * t * R k t - deriv (R k) t by linarith]
      _ ≤ |4 * t * R k t| + |deriv (R k) t| := abs_sub _ _
      _ = 4 * |t| * |R k t| + |deriv (R k) t| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 4 * |t| * ((8 * (1 + |t|) ^ 2) ^ k * 8) + (8 * (1 + |t|) ^ 2) ^ k * (64 * (1 + |t|) ^ 3) := by gcongr
      _ = (8 * (1 + |t|) ^ 2) ^ k * (32 * |t| + 64 * (1 + |t|) ^ 3) := by ring
      _ ≤ ((8 * (1 + |t|) ^ 2) ^ (k + 1) / 8) * (8 * (64 * (1 + |t|) ^ 3)) := by
          gcongr
          nlinarith [abs_nonneg t, sq_nonneg |t|]
      _ = (8 * (1 + |t|) ^ 2) ^ (k + 1) * (64 * (1 + |t|) ^ 3) := by ring

private lemma hasSum_R_eq (t r : ℝ) (hr : |r| < 1 / (64 * (1 + |t|) ^ 2)) :
    HasSum (fun M : ℕ => R M t * r ^ M)
      ((1 / (1 - r ^ 2)) * Real.exp ((2 * r / (1 + r)) * t ^ 2)) := by
  set T : ℝ := |t| + 1
  have hT : 0 < T := by positivity
  set B : ℝ := 8 * (1 + T) ^ 2
  have hB_pos : 0 < B := by positivity
  have hB_le : B ≤ 32 * (1 + |t|) ^ 2 := by
    simp only [B, T]; nlinarith [abs_nonneg t]
  have hr_half : |r| < 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
    have h2 : 1 / (64 * (1 + |t|) ^ 2) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h1pr_pos : 0 < 1 + r := by linarith [(abs_lt.mp hr_half).1]
  have h1mr_pos : 0 < 1 - r := by linarith [(abs_lt.mp hr_half).2]
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith [sq_nonneg r, (abs_lt.mp hr_half).1, (abs_lt.mp hr_half).2]
  have hrB_lt : |r| * B < 1 := by
    calc |r| * B ≤ |r| * (32 * (1 + |t|) ^ 2) := by gcongr
      _ < (1 / (64 * (1 + |t|) ^ 2)) * (32 * (1 + |t|) ^ 2) := by gcongr
      _ = 1 / 2 := by
          have hpos : (1 + |t|) ^ 2 ≠ 0 := by positivity
          field_simp [hpos]; norm_num
      _ < 1 := by norm_num
  have hsum_R_on : ∀ s ∈ Set.Ioo (-T) T, Summable fun M : ℕ => R M s * r ^ M := by
    intro s hs
    have hsT : |s| ≤ T := le_of_lt (abs_lt.mpr hs)
    have hdom : Summable fun M : ℕ => 8 * (|r| * B) ^ M :=
      (summable_geometric_of_lt_one (by positivity) hrB_lt).mul_left 8
    refine Summable.of_norm_bounded hdom fun M => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hRs := R_le_bound M s
    have hBs : 8 * (1 + |s|) ^ 2 ≤ B := by
      simp only [B]; nlinarith [abs_nonneg s]
    calc |R M s| * |r| ^ M
        ≤ ((8 * (1 + |s|) ^ 2) ^ M * 8) * |r| ^ M := by gcongr
      _ ≤ (B ^ M * 8) * |r| ^ M := by gcongr
      _ = 8 * (|r| ^ M * B ^ M) := by ring
      _ = 8 * (|r| * B) ^ M := by rw [← mul_pow]
  let f : ℝ → ℝ := fun s => ∑' M : ℕ, R M s * r ^ M
  let u : ℕ → ℝ := fun M => (64 * (1 + T) ^ 3) * (|r| * B) ^ M
  have hu_sum : Summable u :=
    (summable_geometric_of_lt_one (by positivity) hrB_lt).mul_left (64 * (1 + T) ^ 3)
  have hf_deriv : ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt f (∑' M : ℕ, deriv (R M) s * r ^ M) s := by
    intro s hs
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-T) T := ⟨by linarith, hT⟩
    refine hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      (fun M y _ => ((hasDerivAt_R M y).differentiableAt.hasDerivAt).mul_const (r ^ M))
      (fun M y hy => ?_) h0mem (hsum_R_on 0 h0mem) hs
    have hyT : |y| ≤ T := le_of_lt (abs_lt.mpr hy)
    have hBy : 8 * (1 + |y|) ^ 2 ≤ B := by simp only [B]; nlinarith [abs_nonneg y]
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hd := deriv_R_le_bound M y
    have hcub : 64 * (1 + |y|) ^ 3 ≤ 64 * (1 + T) ^ 3 := by gcongr
    calc |deriv (R M) y| * |r| ^ M
        ≤ ((8 * (1 + |y|) ^ 2) ^ M * (64 * (1 + |y|) ^ 3)) * |r| ^ M := by gcongr
      _ ≤ (B ^ M * (64 * (1 + T) ^ 3)) * |r| ^ M := by gcongr
      _ = (64 * (1 + T) ^ 3) * (|r| ^ M * B ^ M) := by ring
      _ = u M := by simp only [u, mul_pow]
  have hf_ode : ∀ s ∈ Set.Ioo (-T) T,
      (1 + r) * (∑' M : ℕ, deriv (R M) s * r ^ M) = 4 * s * r * f s := by
    intro s hs
    have hsum_d : Summable fun M : ℕ => deriv (R M) s * r ^ M := by
      refine Summable.of_norm_bounded hu_sum fun M => ?_
      have hsT : |s| ≤ T := le_of_lt (abs_lt.mpr hs)
      have hBs : 8 * (1 + |s|) ^ 2 ≤ B := by simp only [B]; nlinarith [abs_nonneg s]
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hd := deriv_R_le_bound M s
      have hcub : 64 * (1 + |s|) ^ 3 ≤ 64 * (1 + T) ^ 3 := by gcongr
      calc |deriv (R M) s| * |r| ^ M
          ≤ ((8 * (1 + |s|) ^ 2) ^ M * (64 * (1 + |s|) ^ 3)) * |r| ^ M := by gcongr
        _ ≤ (B ^ M * (64 * (1 + T) ^ 3)) * |r| ^ M := by gcongr
        _ = (64 * (1 + T) ^ 3) * (|r| ^ M * B ^ M) := by ring
        _ = u M := by simp only [u, mul_pow]
    have hR0_deriv : deriv (R 0) s = 0 := by
      have hR0 : R 0 = fun _ => 1 := by ext y; simp [R, A_zero_left]
      rw [hR0, deriv_const]
    have hshift : ∑' M : ℕ, deriv (R M) s * r ^ M = ∑' M : ℕ, deriv (R (M + 1)) s * r ^ (M + 1) := by
      rw [hsum_d.tsum_eq_zero_add, hR0_deriv, zero_mul, zero_add]
    have hsum_shift : Summable fun M : ℕ => deriv (R (M + 1)) s * r ^ (M + 1) :=
      (summable_nat_add_iff 1).mpr hsum_d
    have hsum_rmul : Summable fun M : ℕ => deriv (R M) s * r ^ (M + 1) := by
      have h := hsum_d.mul_right r
      have heq : (fun M : ℕ => deriv (R M) s * r ^ M * r) = fun M => deriv (R M) s * r ^ (M + 1) := by
        ext M; rw [pow_succ]; ring
      rwa [heq] at h
    have hsum_rhs : (1 + r) * (∑' M : ℕ, deriv (R M) s * r ^ M) =
        ∑' M : ℕ, (deriv (R (M + 1)) s + deriv (R M) s) * r ^ (M + 1) := by
      have hterm1 : (1 + r) * (∑' M : ℕ, deriv (R M) s * r ^ M) =
          (∑' M : ℕ, deriv (R (M + 1)) s * r ^ (M + 1)) +
            r * (∑' M : ℕ, deriv (R M) s * r ^ M) := by
        rw [← hshift]; ring
      rw [hterm1, ← tsum_mul_left]
      have hrmul : (∑' M : ℕ, r * (deriv (R M) s * r ^ M)) =
          ∑' M : ℕ, deriv (R M) s * r ^ (M + 1) := by
        apply tsum_congr; intro M; rw [pow_succ]; ring
      rw [hrmul, ← hsum_shift.tsum_add hsum_rmul]
      apply tsum_congr; intro M; ring
    rw [hsum_rhs]
    simp_rw [deriv_R_step]
    have heq : (fun M : ℕ => 4 * s * R M s * r ^ (M + 1)) =
        fun M : ℕ => (4 * s * r) * (R M s * r ^ M) := by
      ext M; rw [pow_succ]; ring
    rw [heq, tsum_mul_left]
  let h : ℝ → ℝ := fun s => f s * Real.exp (-(2 * r / (1 + r)) * s ^ 2)
  have hh_deriv : ∀ s ∈ Set.Ioo (-T) T, HasDerivAt h 0 s := by
    intro s hs
    have h1 := hf_deriv s hs
    have h2 : HasDerivAt (fun s => Real.exp (-(2 * r / (1 + r)) * s ^ 2))
        (Real.exp (-(2 * r / (1 + r)) * s ^ 2) * (-(2 * r / (1 + r)) * (2 * s))) s := by
      have ha : HasDerivAt (fun s => -(2 * r / (1 + r)) * s ^ 2) (-(2 * r / (1 + r)) * (2 * s)) s := by
        simpa using (hasDerivAt_pow 2 s).const_mul (-(2 * r / (1 + r)))
      exact ha.exp
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    have hode := hf_ode s hs
    have h1pr0 : 1 + r ≠ 0 := h1pr_pos.ne'
    have hfd : ∑' M : ℕ, deriv (R M) s * r ^ M = (4 * s * r / (1 + r)) * f s := by
      field_simp [h1pr0]; linarith
    rw [hfd]; field_simp [h1pr0]; ring
  have hht_eq_h0 : h t = h 0 := by
    rcases lt_trichotomy 0 t with hlt | rfl | hgt
    · have hcont : ContinuousOn h (Set.Icc 0 t) := fun s hs =>
        (hh_deriv s ⟨by linarith [hs.1], by linarith [hs.2, le_abs_self t]⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo 0 t, HasDerivAt h 0 s := fun s hs =>
        hh_deriv s ⟨by linarith [hs.1], by linarith [hs.2, le_abs_self t]⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hlt hcont hdiff
      have ht0 : t - 0 ≠ 0 := by linarith
      have : h t - h 0 = 0 := by
        have := (div_eq_iff ht0).mp hc.symm
        linarith
      linarith
    · rfl
    · have hcont : ContinuousOn h (Set.Icc t 0) := fun s hs =>
        (hh_deriv s ⟨by linarith [hs.1, neg_abs_le t], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo t 0, HasDerivAt h 0 s := fun s hs =>
        hh_deriv s ⟨by linarith [hs.1, neg_abs_le t], by linarith [hs.2]⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hgt hcont hdiff
      have ht0 : 0 - t ≠ 0 := by linarith
      have : h 0 - h t = 0 := by
        have := (div_eq_iff ht0).mp hc.symm
        linarith
      linarith
  have hf0 : f 0 = 1 / (1 - r ^ 2) := by
    have hr2_lt : |r ^ 2| < 1 := by
      rw [abs_pow]
      nlinarith [abs_nonneg r, hr_half]
    have hgeom : HasSum (fun k : ℕ => (r ^ 2) ^ k) (1 / (1 - r ^ 2)) := by
      simpa [one_div] using hasSum_geometric_of_abs_lt_one hr2_lt
    have hhas : HasSum (fun M : ℕ => R M 0 * r ^ M) (1 / (1 - r ^ 2)) := by
      have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
        intro a b hab; dsimp only at hab; omega
      rw [← hinj.hasSum_iff]
      · have hcomp : ((fun M : ℕ => R M 0 * r ^ M) ∘ fun k : ℕ => 2 * k) = fun k => (r ^ 2) ^ k := by
          ext k
          simp only [Function.comp_apply, R_at_zero, pow_mul]
          rw [if_pos ⟨k, by omega⟩, one_mul]
        rwa [hcomp]
      · intro M hM
        have hnot : ¬ Even M := by
          rintro ⟨k, hk⟩
          exact hM ⟨k, by dsimp only; omega⟩
        rw [R_at_zero, if_neg hnot, zero_mul]
    exact hhas.tsum_eq
  have hft : f t = (1 / (1 - r ^ 2)) * Real.exp ((2 * r / (1 + r)) * t ^ 2) := by
    simp only [h, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one, hf0] at hht_eq_h0
    have hexp_mul : Real.exp (-(2 * r / (1 + r)) * t ^ 2) * Real.exp ((2 * r / (1 + r)) * t ^ 2) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    calc f t = f t * (Real.exp (-(2 * r / (1 + r)) * t ^ 2) * Real.exp ((2 * r / (1 + r)) * t ^ 2)) := by
          rw [hexp_mul, mul_one]
      _ = (f t * Real.exp (-(2 * r / (1 + r)) * t ^ 2)) * Real.exp ((2 * r / (1 + r)) * t ^ 2) := by ring
      _ = (1 / (1 - r ^ 2)) * Real.exp ((2 * r / (1 + r)) * t ^ 2) := by rw [hht_eq_h0]
  have htmem : t ∈ Set.Ioo (-T) T := abs_lt.mp (by simp only [T]; linarith)
  rw [← hft]
  exact (hsum_R_on t htmem).hasSum

private noncomputable def Pseq (t : ℝ) : ℕ → ℝ
  | 0 => Real.exp (-t ^ 2) * R 0 t
  | n + 1 => Real.exp (-t ^ 2) * (R (n + 1) t + R n t)

private lemma Pseq_pos (t : ℝ) (ht : 0 < t) (n : ℕ) : 0 < Pseq t n := by
  cases n with
  | zero =>
    simp only [Pseq]
    exact mul_pos (Real.exp_pos _) (R_pos 0 ht)
  | succ k =>
    simp only [Pseq]
    exact mul_pos (Real.exp_pos _) (add_pos (R_pos (k + 1) ht) (R_pos k ht))

private lemma hasSum_Pseq (t r : ℝ) (hr : |r| < 1 / (64 * (1 + |t|) ^ 2)) :
    HasSum (fun n : ℕ => Pseq t n * r ^ n)
      ((1 / (1 - r)) * Real.exp (-t ^ 2 * ((1 - r) / (1 + r)))) := by
  have hr_half : |r| < 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
    have h2 : 1 / (64 * (1 + |t|) ^ 2) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h1pr : 1 + r ≠ 0 := by linarith [(abs_lt.mp hr_half).1]
  have h1mr : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr_half).2]
  have hR := hasSum_R_eq t r hr
  have hR_shift : HasSum (fun n : ℕ => if n = 0 then (0 : ℝ) else R (n - 1) t * r ^ n)
      (r * ((1 / (1 - r ^ 2)) * Real.exp ((2 * r / (1 + r)) * t ^ 2))) := by
    have hmul := hR.mul_left r
    rw [← (Nat.succ_injective).hasSum_iff]
    · have hcomp : ((fun n : ℕ => if n = 0 then (0 : ℝ) else R (n - 1) t * r ^ n) ∘ Nat.succ) =
          fun i => r * (R i t * r ^ i) := by
        ext i; simp only [Function.comp_apply, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, pow_succ]; ring
      rwa [hcomp]
    · intro n hn
      rcases n with _ | k
      · simp
      · exfalso; exact hn ⟨k, rfl⟩
  have hadd := (hR.add hR_shift).mul_left (Real.exp (-t ^ 2))
  have hfun : (fun i : ℕ => Real.exp (-t ^ 2) * (R i t * r ^ i + if i = 0 then (0 : ℝ) else R (i - 1) t * r ^ i)) =
      fun n => Pseq t n * r ^ n := by
    ext n
    cases n with
    | zero => simp [Pseq]
    | succ k => simp [Pseq]; ring
  have hval : Real.exp (-t ^ 2) *
      ((1 / (1 - r ^ 2)) * Real.exp ((2 * r / (1 + r)) * t ^ 2) +
        r * ((1 / (1 - r ^ 2)) * Real.exp ((2 * r / (1 + r)) * t ^ 2))) =
      (1 / (1 - r)) * Real.exp (-t ^ 2 * ((1 - r) / (1 + r))) := by
    have hexp : Real.exp (-t ^ 2) * Real.exp ((2 * r / (1 + r)) * t ^ 2) =
        Real.exp (-t ^ 2 * ((1 - r) / (1 + r))) := by
      rw [← Real.exp_add]
      congr 1; field_simp [h1pr]; ring
    have hfrac : (1 + r) * (1 / (1 - r ^ 2)) = 1 / (1 - r) := by
      have h1mr2 : 1 - r ^ 2 ≠ 0 := by
        have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
        rw [this]; exact mul_ne_zero h1mr h1pr
      field_simp [h1mr, h1mr2]; ring
    calc Real.exp (-t ^ 2) *
            ((1 / (1 - r ^ 2)) * Real.exp ((2 * r / (1 + r)) * t ^ 2) +
              r * ((1 / (1 - r ^ 2)) * Real.exp ((2 * r / (1 + r)) * t ^ 2)))
        = ((1 + r) * (1 / (1 - r ^ 2))) * (Real.exp (-t ^ 2) * Real.exp ((2 * r / (1 + r)) * t ^ 2)) := by ring
      _ = (1 / (1 - r)) * Real.exp (-t ^ 2 * ((1 - r) / (1 + r))) := by rw [hfrac, hexp]
  rwa [hfun, hval] at hadd

private lemma Pseq_bound (t : ℝ) :
    ∃ C M : ℝ, 0 ≤ C ∧ 1 ≤ M ∧ ∀ n : ℕ, |Pseq t n| ≤ C * M ^ n := by
  set M : ℝ := 8 * (1 + |t|) ^ 2
  have hM : 1 ≤ M := by simp only [M]; nlinarith [abs_nonneg t]
  refine ⟨Real.exp (-t ^ 2) * 16, M, by positivity, hM, fun n => ?_⟩
  cases n with
  | zero =>
    simp only [Pseq, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, mul_one]
    have h := R_le_bound 0 t
    simp only [pow_zero, one_mul] at h
    nlinarith [Real.exp_pos (-t ^ 2)]
  | succ k =>
    simp only [Pseq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := R_le_bound (k + 1) t
    have h2 := R_le_bound k t
    have hpow : M ^ k ≤ M ^ (k + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ M) k]
    have hsum : |R (k + 1) t + R k t| ≤ 16 * M ^ (k + 1) := by
      calc |R (k + 1) t + R k t| ≤ |R (k + 1) t| + |R k t| := abs_add_le _ _
        _ ≤ M ^ (k + 1) * 8 + M ^ k * 8 := by linarith
        _ ≤ M ^ (k + 1) * 8 + M ^ (k + 1) * 8 := by linarith
        _ = 16 * M ^ (k + 1) := by ring
    calc Real.exp (-t ^ 2) * |R (k + 1) t + R k t|
        ≤ Real.exp (-t ^ 2) * (16 * M ^ (k + 1)) := by gcongr
      _ = Real.exp (-t ^ 2) * 16 * M ^ (k + 1) := by ring

private lemma eq_zero_of_pow_series_eq_zero {c : ℕ → ℝ} {δ C M : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hbound : ∀ n, |c n| ≤ C * M ^ n)
    (hsum : ∀ r, |r| < δ → HasSum (fun n => c n * r ^ n) 0) :
    ∀ n, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hne
    have hpos : 0 < |c n| := abs_pos.mpr hne
    let r0 : ℝ := min (δ / 2) (min (1 / (2 * M)) (|c n| / (4 * (C * M ^ (n + 1) + 1))))
    have hr0_pos : 0 < r0 := by
      refine lt_min (by positivity) (lt_min (by positivity) ?_)
      have hden : 0 < 4 * (C * M ^ (n + 1) + 1) := by positivity
      exact div_pos hpos hden
    have hr0_lt_δ : |r0| < δ := by
      rw [abs_of_pos hr0_pos]
      have : r0 ≤ δ / 2 := min_le_left _ _
      linarith
    have hr0M : M * r0 ≤ 1 / 2 := by
      have : r0 ≤ 1 / (2 * M) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hM0 : 0 < M := by linarith
      calc M * r0 ≤ M * (1 / (2 * M)) := by gcongr
        _ = 1 / 2 := by field_simp [hM0.ne']
    have h0 := (hsum r0 hr0_lt_δ).tsum_eq
    have hsumm : Summable fun k => c k * r0 ^ k := (hsum r0 hr0_lt_δ).summable
    have hsplit := hsumm.sum_add_tsum_nat_add (n + 1)
    rw [h0] at hsplit
    have hfin : ∑ i ∈ Finset.range (n + 1), c i * r0 ^ i = c n * r0 ^ n := by
      rw [Finset.sum_eq_single n]
      · intro i hi hin
        have hilt : i < n := by have := Finset.mem_range.mp hi; omega
        rw [ih i hilt, zero_mul]
      · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
    rw [hfin] at hsplit
    have hcn_eq : c n * r0 ^ n = - ∑' k, c (k + (n + 1)) * r0 ^ (k + (n + 1)) := by linarith
    have htail_dom : Summable fun k => (C * M ^ (n + 1) * r0 ^ (n + 1)) * (M * r0) ^ k :=
      (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
    have htail_abs_summ : Summable fun k : ℕ => ‖c (k + (n + 1)) * r0 ^ (k + (n + 1))‖ := by
      refine Summable.of_norm_bounded htail_dom fun k => ?_
      rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr0_pos]
      calc |c (k + (n + 1))| * r0 ^ (k + (n + 1))
          ≤ (C * M ^ (k + (n + 1))) * r0 ^ (k + (n + 1)) := by gcongr; exact hbound _
        _ = (C * M ^ (n + 1) * r0 ^ (n + 1)) * (M * r0) ^ k := by
            rw [pow_add, pow_add, mul_pow]; ring
    have htail_bound : |∑' k, c (k + (n + 1)) * r0 ^ (k + (n + 1))| ≤
        (C * M ^ (n + 1) * r0 ^ (n + 1)) * (1 - M * r0)⁻¹ := by
      calc |∑' k, c (k + (n + 1)) * r0 ^ (k + (n + 1))|
          ≤ ∑' k, |c (k + (n + 1)) * r0 ^ (k + (n + 1))| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_abs_summ
        _ ≤ ∑' k, (C * M ^ (n + 1) * r0 ^ (n + 1)) * (M * r0) ^ k := by
            refine Summable.tsum_le_tsum (fun k => ?_) ?_ htail_dom
            · rw [abs_mul, abs_pow, abs_of_pos hr0_pos]
              calc |c (k + (n + 1))| * r0 ^ (k + (n + 1))
                  ≤ (C * M ^ (k + (n + 1))) * r0 ^ (k + (n + 1)) := by gcongr; exact hbound _
                _ = (C * M ^ (n + 1) * r0 ^ (n + 1)) * (M * r0) ^ k := by
                    rw [pow_add, pow_add, mul_pow]; ring
            · simpa only [Real.norm_eq_abs] using htail_abs_summ
        _ = (C * M ^ (n + 1) * r0 ^ (n + 1)) * (1 - M * r0)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    have hinv_le : (1 - M * r0)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hr0_le : r0 ≤ |c n| / (4 * (C * M ^ (n + 1) + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hprod_le : |c n| * r0 ^ n ≤ (C * M ^ (n + 1) * r0 ^ (n + 1)) * 2 := by
      have h1 : |c n| * r0 ^ n = |c n * r0 ^ n| := by rw [abs_mul, abs_pow, abs_of_pos hr0_pos]
      rw [h1, hcn_eq, abs_neg]
      exact le_trans htail_bound (mul_le_mul_of_nonneg_left hinv_le (by positivity))
    have hdiv : |c n| ≤ 2 * (C * M ^ (n + 1)) * r0 := by
      have hrn_pos : 0 < r0 ^ n := pow_pos hr0_pos n
      have h1 : |c n| * r0 ^ n ≤ (2 * (C * M ^ (n + 1)) * r0) * r0 ^ n := by
        rw [pow_succ r0 n] at hprod_le; linarith
      exact le_of_mul_le_mul_right h1 hrn_pos
    have hlt_cn : 2 * (C * M ^ (n + 1)) * r0 < |c n| := by
      have hden_pos : 0 < 4 * (C * M ^ (n + 1) + 1) := by positivity
      calc 2 * (C * M ^ (n + 1)) * r0
          ≤ 2 * (C * M ^ (n + 1)) * (|c n| / (4 * (C * M ^ (n + 1) + 1))) := by gcongr
        _ < 2 * (C * M ^ (n + 1) + 1) * (|c n| / (4 * (C * M ^ (n + 1) + 1))) := by
            gcongr; linarith
        _ = |c n| / 2 := by field_simp [hden_pos.ne']; ring
        _ < |c n| := by linarith
    linarith

private lemma main_proof (n : ℕ) (x : ℝ) (hx : 0 < x) : I n x < 1 := by
  set t : ℝ := Real.sqrt (1 / x)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = 1 / x := Real.sq_sqrt (by positivity)
  set δ : ℝ := 1 / (64 * (1 + |t|) ^ 2)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    have h1 : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
    simp only [δ]
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨C1, hC1⟩ := I_abs_bound x hx
  obtain ⟨C2, M2, hC2, hM2, hP2⟩ := Pseq_bound t
  have hC1_nn : 0 ≤ max C1 0 := le_max_right _ _
  have hdiff_zero : ∀ k : ℕ, (1 - I k x) - Pseq t k = 0 := by
    refine eq_zero_of_pow_series_eq_zero hδ (add_nonneg hC1_nn hC2) hM2 (fun k => ?_) (fun r hr => ?_)
    · calc |(1 - I k x) - Pseq t k| ≤ |1 - I k x| + |Pseq t k| := abs_sub _ _
        _ ≤ max C1 0 + C2 * M2 ^ k := by linarith [hC1 k, le_max_left C1 0, hP2 k]
        _ ≤ max C1 0 * M2 ^ k + C2 * M2 ^ k := by
            have h1 : 1 ≤ M2 ^ k := one_le_pow₀ hM2
            nlinarith [hC1_nn]
        _ = (max C1 0 + C2) * M2 ^ k := by ring
    · have h1 := hasSum_one_sub_I x r hx (lt_trans hr hδ1)
      have h2 := hasSum_Pseq t r hr
      have hsub := h1.sub h2
      have hfun : (fun k : ℕ => r ^ k * (1 - I k x) - Pseq t k * r ^ k) =
          fun k => ((1 - I k x) - Pseq t k) * r ^ k := by ext k; ring
      have hval : (1 / (1 - r)) * Real.exp (-(1 / x) * ((1 - r) / (1 + r))) -
          (1 / (1 - r)) * Real.exp (-t ^ 2 * ((1 - r) / (1 + r))) = 0 := by
        rw [ht2, sub_self]
      rwa [hfun, hval] at hsub
  have heq : 1 - I n x = Pseq t n := sub_eq_zero.mp (hdiff_zero n)
  linarith [Pseq_pos t ht n]

end OMA.Proof_mo_243820

theorem OMA.solution : type_of% @OMA.S_mo_243820.main :=
  fun n x hx => OMA.Proof_mo_243820.main_proof n x hx
