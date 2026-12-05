import OMAStatements.S_arxiv_2407_06929

open scoped ENNReal Real
open Complex Real MeasureTheory Filter Topology

namespace OMA.P_arxiv_2407_06929

/-- The scalar WaveHoltz amplification factor
`β(z) = (1 / π) * ∫ t in 0..2π, (cos t - 1/4) * exp(z * t) dt`. -/
private noncomputable def whBeta (z : ℂ) : ℂ :=
  ((Real.pi : ℂ)⁻¹) * ∫ t in (0 : ℝ)..(2 * Real.pi),
    ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))

private lemma whBeta_conj (z : ℂ) : whBeta (starRingEnd ℂ z) = starRingEnd ℂ (whBeta z) := by
  unfold whBeta
  rw [map_mul, map_inv₀, Complex.conj_ofReal]
  congr 1
  have h1 : starRingEnd ℂ (∫ t in (0 : ℝ)..(2 * Real.pi),
      ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))) := by
    have hcont : Continuous (fun t : ℝ => ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))) := by
      fun_prop
    simpa using (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (hcont.intervalIntegrable (0 : ℝ) (2 * Real.pi))).symm
  rw [h1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

private lemma whBeta_zero : whBeta 0 = -(1 / 2 : ℂ) := by
  unfold whBeta
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ => ((Real.sin s - s / 4 : ℝ) : ℂ))
        (((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (0 * (t : ℂ))) t := by
    intro t _
    have h0 : HasDerivAt (fun s : ℝ => Real.sin s - s / 4) (Real.cos t - 1 / 4) t := by
      have hs := Real.hasDerivAt_sin t
      have hl : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) t := by
        simpa using (hasDerivAt_id t).div_const (4 : ℝ)
      exact hs.sub hl
    have hc := h0.ofReal_comp
    simpa [zero_mul, Complex.exp_zero, mul_one] using hc
  have hint : IntervalIntegrable
      (fun t : ℝ => ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (0 * (t : ℂ)))
      volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.sin_two_pi, Real.sin_zero, zero_sub, zero_div, sub_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

private lemma whBeta_I : whBeta Complex.I = 1 := by
  unfold whBeta
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt
        (fun s : ℝ =>
          ((s : ℂ) / 2) + Complex.exp (2 * Complex.I * (s : ℂ)) / (4 * Complex.I) -
            Complex.exp (Complex.I * (s : ℂ)) / (4 * Complex.I))
        (((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))) t := by
    intro t _
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) / 2) (1 / 2) t := hid.div_const 2
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (2 * Complex.I * (s : ℂ)) / (4 * Complex.I))
        (Complex.exp (2 * Complex.I * (t : ℂ)) / 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 2 * Complex.I * (s : ℂ)) (2 * Complex.I) t := by
        simpa using hid.const_mul (2 * Complex.I)
      have hb := ha.cexp
      have hc := hb.div_const (4 * Complex.I)
      have hv : Complex.exp (2 * Complex.I * (t : ℂ)) * (2 * Complex.I) / (4 * Complex.I) =
          Complex.exp (2 * Complex.I * (t : ℂ)) / 2 := by
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
        ring
      rwa [hv] at hc
    have h3 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)) / (4 * Complex.I))
        (Complex.exp (Complex.I * (t : ℂ)) / 4) t := by
      have ha : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
        simpa using hid.const_mul Complex.I
      have hb := ha.cexp
      have hc := hb.div_const (4 * Complex.I)
      have hv : Complex.exp (Complex.I * (t : ℂ)) * Complex.I / (4 * Complex.I) =
          Complex.exp (Complex.I * (t : ℂ)) / 4 := by
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
      rwa [hv] at hc
    have htot := (h1.fun_add h2).fun_sub h3
    have hval : (1 / 2 : ℂ) + Complex.exp (2 * Complex.I * (t : ℂ)) / 2 -
        Complex.exp (Complex.I * (t : ℂ)) / 4 =
        ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by
      have hcos : ((Real.cos t : ℝ) : ℂ) =
          (Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-(Complex.I * (t : ℂ)))) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos]
        congr 1
        have ha1 : (t : ℂ) * Complex.I = Complex.I * (t : ℂ) := by ring
        have ha2 : -(t : ℂ) * Complex.I = -(Complex.I * (t : ℂ)) := by ring
        rw [ha1, ha2]
      rw [Complex.ofReal_sub, hcos]
      push_cast
      have hexp2 : Complex.exp (2 * Complex.I * (t : ℂ)) =
          Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; ring
      have hexp0 : Complex.exp (-(Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      rw [hexp2]
      linear_combination -(1 / 2 : ℂ) * hexp0
    rwa [hval] at htot
  have hint : IntervalIntegrable
      (fun t : ℝ => ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
      volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have he1 : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    push_cast
    rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  have he2 : Complex.exp (2 * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have : 2 * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I) + (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  rw [he1, he2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_div]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

private lemma whBeta_closed {z : ℂ} (hz0 : z ≠ 0) (hzI : z ^ 2 + 1 ≠ 0) :
    whBeta z = (Complex.exp (2 * Real.pi * z) - 1) * (3 * z ^ 2 - 1) /
      (4 * Real.pi * z * (z ^ 2 + 1)) := by
  unfold whBeta
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt
        (fun s : ℝ =>
          ((z * (Real.cos s : ℂ) + (Real.sin s : ℂ)) / (z ^ 2 + 1) - 1 / (4 * z)) *
            Complex.exp (z * (s : ℂ)))
        (((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))) t := by
    intro t _
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hcos : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t := by
      simpa using (Real.hasDerivAt_cos t).ofReal_comp
    have hsin : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Real.cos t : ℂ) t :=
      (Real.hasDerivAt_sin t).ofReal_comp
    have hnum : HasDerivAt (fun s : ℝ => z * (Real.cos s : ℂ) + (Real.sin s : ℂ))
        (z * -(Real.sin t : ℂ) + (Real.cos t : ℂ)) t :=
      (hcos.const_mul z).add hsin
    have hcoef : HasDerivAt
        (fun s : ℝ => (z * (Real.cos s : ℂ) + (Real.sin s : ℂ)) / (z ^ 2 + 1) - 1 / (4 * z))
        ((z * -(Real.sin t : ℂ) + (Real.cos t : ℂ)) / (z ^ 2 + 1)) t :=
      (hnum.div_const (z ^ 2 + 1)).sub_const (1 / (4 * z))
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (z * (s : ℂ)))
        (Complex.exp (z * (t : ℂ)) * z) t := by
      have ha : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z t := by
        simpa using hid.const_mul z
      exact ha.cexp
    have hprod := hcoef.mul hexp
    have hval : ((z * -(Real.sin t : ℂ) + (Real.cos t : ℂ)) / (z ^ 2 + 1)) * Complex.exp (z * (t : ℂ)) +
        ((z * (Real.cos t : ℂ) + (Real.sin t : ℂ)) / (z ^ 2 + 1) - 1 / (4 * z)) *
          (Complex.exp (z * (t : ℂ)) * z) =
        ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (t : ℂ)) := by
      push_cast
      field_simp [hz0, hzI]
      ring
    rwa [hval] at hprod
  have hint : IntervalIntegrable
      (fun t : ℝ => ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (t : ℂ)))
      volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero,
    Complex.ofReal_one, Complex.ofReal_zero, mul_one, add_zero, mul_zero, Complex.exp_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show z * ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * z by push_cast; ring]
  field_simp [hz0, hzI, hpi]
  ring

private lemma whBeta_differentiable : Differentiable ℂ whBeta := by
  intro z₀
  unfold whBeta
  apply DifferentiableAt.const_mul
  set R : ℝ := ‖z₀‖ + 1
  have hball : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable
        (fun t : ℝ => ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (t : ℂ)))
        (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    refine Filter.Eventually.of_forall fun z => ?_
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have hF_int : IntervalIntegrable
      (fun t : ℝ => ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (z₀ * (t : ℂ)))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => ((Real.cos t - 1 / 4 : ℝ) : ℂ) * (Complex.exp (z₀ * (t : ℂ)) * (t : ℂ)))
      (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      ∀ z ∈ Metric.ball z₀ 1,
        ‖((Real.cos t - 1 / 4 : ℝ) : ℂ) * (Complex.exp (z * (t : ℂ)) * (t : ℂ))‖ ≤
          (5 / 4) * (2 * Real.pi) * Real.exp (R * (2 * Real.pi)) := by
    refine Filter.Eventually.of_forall fun t ht z hz => ?_
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht2 : t ≤ 2 * Real.pi := ht.2
    have hcos : ‖((Real.cos t - 1 / 4 : ℝ) : ℂ)‖ ≤ 5 / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hc := Real.abs_cos_le_one t
      rw [abs_le] at hc ⊢
      constructor <;> linarith
    have hzR : ‖z‖ ≤ R := by
      have := Metric.mem_ball.mp hz
      have h1 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
      rw [dist_eq_norm] at this
      linarith
    have hre : (z * (t : ℂ)).re ≤ R * (2 * Real.pi) := by
      have h1 : (z * (t : ℂ)).re = z.re * t := by simp
      rw [h1]
      have h2 : z.re ≤ ‖z‖ := Complex.re_le_norm z
      have h3 : z.re * t ≤ R * t := mul_le_mul_of_nonneg_right (h2.trans hzR) ht0
      have hR0 : 0 ≤ R := by positivity
      exact h3.trans (mul_le_mul_of_nonneg_left ht2 hR0)
    have hexp : ‖Complex.exp (z * (t : ℂ))‖ ≤ Real.exp (R * (2 * Real.pi)) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr hre
    have htn : ‖(t : ℂ)‖ ≤ 2 * Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact ht2
    calc ‖((Real.cos t - 1 / 4 : ℝ) : ℂ) * (Complex.exp (z * (t : ℂ)) * (t : ℂ))‖
        = ‖((Real.cos t - 1 / 4 : ℝ) : ℂ)‖ * (‖Complex.exp (z * (t : ℂ))‖ * ‖(t : ℂ)‖) := by
            rw [norm_mul, norm_mul]
      _ ≤ (5 / 4) * (Real.exp (R * (2 * Real.pi)) * (2 * Real.pi)) := by
            gcongr
      _ = (5 / 4) * (2 * Real.pi) * Real.exp (R * (2 * Real.pi)) := by ring
  have hdiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt
          (fun w : ℂ => ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (w * (t : ℂ)))
          (((Real.cos t - 1 / 4 : ℝ) : ℂ) * (Complex.exp (z * (t : ℂ)) * (t : ℂ))) z := by
    refine Filter.Eventually.of_forall fun t _ z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => w * (t : ℂ)) (t : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (t : ℂ)
    exact ((Complex.hasDerivAt_exp _).comp z h1).const_mul _
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff).2.differentiableAt

/-! ### Elementary real inequalities for `exp` and `sin` -/

private lemma exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h1 : ∀ s ≥ 0, 1 - s ≤ Real.exp (-s) := fun s _ => by
    have := Real.add_one_le_exp (-s)
    linarith
  have hd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x))
        (Real.exp (-s) - (1 - s)) s := by
    intro s _
    have hpoly : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + s) s := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        have h := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        rwa [zero_sub] at h
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
        have h := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
        have hv : ((2 : ℕ) : ℝ) * s ^ (2 - 1) / (2 : ℝ) = s := by norm_num
        rwa [hv] at h
      exact ha.fun_add hb
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    have h := hpoly.fun_sub hexp
    have hv : (-1 + s) - (-Real.exp (-s)) = Real.exp (-s) - (1 - s) := by ring
    rwa [hv] at h
  have hmono : MonotoneOn (fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hd x hx0).deriv]
        linarith [h1 x hx0])
  have h0 : 0 ≤ 1 - t + t ^ 2 / 2 - Real.exp (-t) := by
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp at this
    linarith
  linarith

private lemma exp_neg_ge_cubic {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  have hd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
        ((1 - s + s ^ 2 / 2) - Real.exp (-s)) s := by
    intro s _
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    have hpoly : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
        (-1 + s - s ^ 2 / 2) s := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        have h := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        rwa [zero_sub] at h
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
        have h := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
        have hv : ((2 : ℕ) : ℝ) * s ^ (2 - 1) / (2 : ℝ) = s := by norm_num
        rwa [hv] at h
      have hc : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (s ^ 2 / 2) s := by
        have h := (hasDerivAt_pow 3 s).div_const (6 : ℝ)
        have hv : ((3 : ℕ) : ℝ) * s ^ (3 - 1) / (6 : ℝ) = s ^ 2 / 2 := by norm_num; ring
        rwa [hv] at h
      exact (ha.fun_add hb).fun_sub hc
    have h := hexp.fun_sub hpoly
    have hv : -Real.exp (-s) - (-1 + s - s ^ 2 / 2) = (1 - s + s ^ 2 / 2) - Real.exp (-s) := by ring
    rwa [hv] at h
  have hmono : MonotoneOn (fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hd x hx0).deriv]
        linarith [exp_neg_le_quad hx0])
  have h0 : 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) := by
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp at this
    linarith
  linarith

private lemma cos_ge_one_sub_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x => Real.cos x - (1 - x ^ 2 / 2)) (s - Real.sin s) s := by
    intro s _
    have hc := Real.hasDerivAt_cos s
    have hp : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2) (-s) s := by
      have hq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
        have h := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
        have hv : ((2 : ℕ) : ℝ) * s ^ (2 - 1) / (2 : ℝ) = s := by norm_num
        rwa [hv] at h
      have h := (hasDerivAt_const s (1 : ℝ)).fun_sub hq
      rwa [zero_sub] at h
    have h := hc.fun_sub hp
    have hv : -Real.sin s - (-s) = s - Real.sin s := by ring
    rwa [hv] at h
  have hmono : MonotoneOn (fun x => Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hd x hx0).deriv]
        linarith [Real.sin_le hx0])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp at h0
  linarith

private lemma sin_ge_sub_cube {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  have hd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x => Real.sin x - (x - x ^ 3 / 6)) (Real.cos s - (1 - s ^ 2 / 2)) s := by
    intro s _
    have hs := Real.hasDerivAt_sin s
    have hp : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - s ^ 2 / 2) s := by
      have hc : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (s ^ 2 / 2) s := by
        have h := (hasDerivAt_pow 3 s).div_const (6 : ℝ)
        have hv : ((3 : ℕ) : ℝ) * s ^ (3 - 1) / (6 : ℝ) = s ^ 2 / 2 := by norm_num; ring
        rwa [hv] at h
      exact (hasDerivAt_id s).fun_sub hc
    exact hs.fun_sub hp
  have hmono : MonotoneOn (fun x => Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hd x hx0).deriv]
        linarith [cos_ge_one_sub_sq_div_two hx0])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp at h0
  linarith

private lemma cos_le_quartic {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
        (Real.sin s - (s - s ^ 3 / 6)) s := by
    intro s _
    have hc := Real.hasDerivAt_cos s
    have hp : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24) (-s + s ^ 3 / 6) s := by
      have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2) (-s) s := by
        have hq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
          have h := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
          have hv : ((2 : ℕ) : ℝ) * s ^ (2 - 1) / (2 : ℝ) = s := by norm_num
          rwa [hv] at h
        have h := (hasDerivAt_const s (1 : ℝ)).fun_sub hq
        rwa [zero_sub] at h
      have h4 : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (s ^ 3 / 6) s := by
        have h := (hasDerivAt_pow 4 s).div_const (24 : ℝ)
        have hv : ((4 : ℕ) : ℝ) * s ^ (4 - 1) / (24 : ℝ) = s ^ 3 / 6 := by norm_num; ring
        rwa [hv] at h
      exact h2.fun_add h4
    have h := hp.fun_sub hc
    have hv : (-s + s ^ 3 / 6) - (-Real.sin s) = Real.sin s - (s - s ^ 3 / 6) := by ring
    rwa [hv] at h
  have hmono : MonotoneOn (fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hd x hx0).deriv]
        linarith [sin_ge_sub_cube hx0])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp at h0
  linarith

private lemma sin_le_quintic {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have hd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
        ((1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) s := by
    intro s _
    have hs := Real.hasDerivAt_sin s
    have hp : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120)
        (1 - s ^ 2 / 2 + s ^ 4 / 24) s := by
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (s ^ 2 / 2) s := by
        have h := (hasDerivAt_pow 3 s).div_const (6 : ℝ)
        have hv : ((3 : ℕ) : ℝ) * s ^ (3 - 1) / (6 : ℝ) = s ^ 2 / 2 := by norm_num; ring
        rwa [hv] at h
      have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 120) (s ^ 4 / 24) s := by
        have h := (hasDerivAt_pow 5 s).div_const (120 : ℝ)
        have hv : ((5 : ℕ) : ℝ) * s ^ (5 - 1) / (120 : ℝ) = s ^ 4 / 24 := by norm_num; ring
        rwa [hv] at h
      exact ((hasDerivAt_id s).fun_sub h3).fun_add h5
    exact hp.fun_sub hs
  have hmono : MonotoneOn (fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hd x hx0).deriv]
        linarith [cos_le_quartic hx0])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp at h0
  linarith

/-! ### Bounds on `‖whBeta z‖` across regions -/

private lemma whBeta_norm_le_of_re_le_neg {z : ℂ} (hre : z.re ≤ -1 / 2) :
    ‖whBeta z‖ ≤ 9 / 10 := by
  unfold whBeta
  have hu : 1 / 2 ≤ -z.re := by linarith
  have hu0 : 0 < -z.re := by linarith
  have hint_bound : ‖∫ t in (0 : ℝ)..(2 * Real.pi),
      ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))‖ ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), (5 / 4 : ℝ) * Real.exp (z.re * t) := by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi).trans ?_
    refine intervalIntegral.integral_mono_on h2pi ?_ ?_ fun t _ => ?_
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre_mul : (z * (t : ℂ)).re = z.re * t := by simp
      rw [hre_mul]
      have hc : |Real.cos t - 1 / 4| ≤ 5 / 4 := by
        have := Real.abs_cos_le_one t
        rw [abs_le] at this ⊢
        constructor <;> linarith
      exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  have hint_val : ∫ t in (0 : ℝ)..(2 * Real.pi), (5 / 4 : ℝ) * Real.exp (z.re * t) =
      (5 / 4 : ℝ) * (1 - Real.exp (z.re * (2 * Real.pi))) / (-z.re) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => (5 / 4 : ℝ) * Real.exp (z.re * s) / z.re)
          ((5 / 4 : ℝ) * Real.exp (z.re * t)) t := by
      intro t _
      have ha : HasDerivAt (fun s : ℝ => z.re * s) z.re t := by
        simpa using (hasDerivAt_id t).const_mul z.re
      have hb := ((Real.hasDerivAt_exp (z.re * t)).comp t ha).const_mul (5 / 4 : ℝ)
      have hc := hb.div_const z.re
      have hv : (5 / 4 : ℝ) * (Real.exp (z.re * t) * z.re) / z.re =
          (5 / 4 : ℝ) * Real.exp (z.re * t) := by
        have hzre : z.re ≠ 0 := by linarith
        field_simp [hzre]
      rwa [hv] at hc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hzre : z.re ≠ 0 := by linarith
    field_simp [hzre]
    ring
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp0 : 0 < Real.exp (z.re * (2 * Real.pi)) := Real.exp_pos _
  have h1 : (5 / 4 : ℝ) * (1 - Real.exp (z.re * (2 * Real.pi))) / (-z.re) ≤ 5 / 2 := by
    rw [div_le_iff₀ hu0]
    nlinarith
  have h2 : Real.pi⁻¹ * ‖∫ t in (0 : ℝ)..(2 * Real.pi),
      ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))‖ ≤ Real.pi⁻¹ * (5 / 2) :=
    mul_le_mul_of_nonneg_left (hint_bound.trans (by rw [hint_val]; exact h1)) (inv_nonneg.mpr Real.pi_pos.le)
  have h3 : Real.pi⁻¹ * (5 / 2) ≤ 9 / 10 := by
    rw [inv_mul_eq_div, div_le_iff₀ Real.pi_pos]
    linarith
  exact h2.trans h3

private lemma whBeta_norm_le_of_large {z : ℂ} (hre : z.re ≤ 0) (hnorm : 2 ≤ ‖z‖) :
    ‖whBeta z‖ ≤ 9 / 10 := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; linarith
  have hz2 : 3 ≤ ‖z ^ 2 + 1‖ := by
    have h1 : ‖z‖ ^ 2 - 1 ≤ ‖z ^ 2 + 1‖ := by
      have hsub := norm_sub_norm_le (z ^ 2) (-1 : ℂ)
      rw [sub_neg_eq_add, norm_pow, norm_neg, norm_one] at hsub
      exact hsub
    nlinarith
  have hzI : z ^ 2 + 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hz2; linarith
  rw [whBeta_closed hz0 hzI]
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hexp : ‖Complex.exp (2 * Real.pi * z) - 1‖ ≤ 2 := by
    have h1 : ‖Complex.exp (2 * Real.pi * z)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre2 : (2 * Real.pi * z).re = 2 * Real.pi * z.re := by simp
      rw [hre2]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hre)
    calc ‖Complex.exp (2 * Real.pi * z) - 1‖
        ≤ ‖Complex.exp (2 * Real.pi * z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hnum : ‖3 * z ^ 2 - 1‖ ≤ (13 / 4 : ℝ) * ‖z‖ ^ 2 := by
    calc ‖3 * z ^ 2 - 1‖
        ≤ ‖3 * z ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 3 * ‖z‖ ^ 2 + 1 := by rw [norm_mul, Complex.norm_ofNat, norm_pow, norm_one]
      _ ≤ (13 / 4 : ℝ) * ‖z‖ ^ 2 := by nlinarith
  have hden : (3 / 4 : ℝ) * ‖z‖ ^ 2 ≤ ‖z ^ 2 + 1‖ := by
    have h1 : ‖z‖ ^ 2 - 1 ≤ ‖z ^ 2 + 1‖ := by
      have hsub := norm_sub_norm_le (z ^ 2) (-1 : ℂ)
      rw [sub_neg_eq_add, norm_pow, norm_neg, norm_one] at hsub
      exact hsub
    nlinarith
  have hden_pos : 0 < 4 * Real.pi * ‖z‖ * ‖z ^ 2 + 1‖ := by positivity
  rw [div_le_iff₀ hden_pos]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hprod1 : ‖Complex.exp (2 * Real.pi * z) - 1‖ * ‖3 * z ^ 2 - 1‖ ≤
      2 * ((13 / 4 : ℝ) * ‖z‖ ^ 2) :=
    mul_le_mul hexp hnum (norm_nonneg _) (by positivity)
  have hprod2 : 4 * Real.pi * ‖z‖ * ((3 / 4 : ℝ) * ‖z‖ ^ 2) ≤
      4 * Real.pi * ‖z‖ * ‖z ^ 2 + 1‖ :=
    mul_le_mul_of_nonneg_left hden (by positivity)
  have h3 : (13 / 2 : ℝ) * ‖z‖ ^ 2 ≤
      (9 / 10 : ℝ) * (4 * Real.pi * ‖z‖ * ((3 / 4 : ℝ) * ‖z‖ ^ 2)) := by
    have hpi_z : (6 : ℝ) ≤ Real.pi * ‖z‖ := by nlinarith
    have hcoef : (13 / 2 : ℝ) ≤ (27 / 10 : ℝ) * (Real.pi * ‖z‖) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖z‖)
    linarith
  linarith

private lemma whBeta_imag_lt_one {y : ℝ} (hy0 : 0 < y) (hy2 : y ≤ 2) (hy1 : y ≠ 1) :
    ‖whBeta (Complex.I * (y : ℂ))‖ < 1 := by
  have hz0 : Complex.I * (y : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne')
  have hy2ne : y ^ 2 - 1 ≠ 0 := by
    intro h
    have : (y - 1) * (y + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hy1 (by linarith)
    · linarith
  have hzI : (Complex.I * (y : ℂ)) ^ 2 + 1 ≠ 0 := by
    have hsq : (Complex.I * (y : ℂ)) ^ 2 + 1 = ((1 - y ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, Complex.I_sq]; ring
    rw [hsq]
    exact Complex.ofReal_ne_zero.mpr (fun h => hy2ne (by linarith))
  rw [whBeta_closed hz0 hzI]
  -- Simplify norm of each piece
  have hexp_norm : ‖Complex.exp (2 * Real.pi * (Complex.I * (y : ℂ))) - 1‖ =
      2 * |Real.sin (Real.pi * y)| := by
    have h1 : Complex.exp (2 * Real.pi * (Complex.I * (y : ℂ))) - 1 =
        Complex.exp ((Real.pi * y : ℝ) * Complex.I) *
          (Complex.exp ((Real.pi * y : ℝ) * Complex.I) -
            Complex.exp (-((Real.pi * y : ℝ) * Complex.I))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      congr 2; push_cast; ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h2 : Complex.exp ((Real.pi * y : ℝ) * Complex.I) -
        Complex.exp (-((Real.pi * y : ℝ) * Complex.I)) =
        2 * Complex.I * (Real.sin (Real.pi * y) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hneg : -((Real.pi * y : ℝ) : ℂ) * Complex.I =
          -(((Real.pi * y : ℝ) : ℂ) * Complex.I) := by ring
      rw [hneg]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have hnum_norm : ‖3 * (Complex.I * (y : ℂ)) ^ 2 - 1‖ = 3 * y ^ 2 + 1 := by
    have h1 : 3 * (Complex.I * (y : ℂ)) ^ 2 - 1 = (-(3 * y ^ 2 + 1) : ℝ) := by
      push_cast; rw [mul_pow, Complex.I_sq]; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hden1_norm : ‖(4 : ℂ) * Real.pi * (Complex.I * (y : ℂ))‖ = 4 * Real.pi * y := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos hy0, one_mul]
  have hden2_norm : ‖(Complex.I * (y : ℂ)) ^ 2 + 1‖ = |y ^ 2 - 1| := by
    have h1 : (Complex.I * (y : ℂ)) ^ 2 + 1 = (-(y ^ 2 - 1) : ℝ) := by
      push_cast; rw [mul_pow, Complex.I_sq]; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  rw [norm_div, norm_mul, norm_mul, hexp_norm, hnum_norm, hden1_norm, hden2_norm]
  have hden_pos : 0 < 4 * Real.pi * y * |y ^ 2 - 1| := by
    have : 0 < |y ^ 2 - 1| := abs_pos.mpr hy2ne
    positivity
  rw [div_lt_one hden_pos]
  -- Goal: 2 * |sin(π y)| * (3 y^2 + 1) < 4 * π * y * |y^2 - 1|
  -- Equivalent to: |sin(π y)| * (3 y^2 + 1) < 2 * π * y * |y^2 - 1|
  suffices h : |Real.sin (Real.pi * y)| * (3 * y ^ 2 + 1) < 2 * Real.pi * y * |y ^ 2 - 1| by
    linarith
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  by_cases hmid : |y - 1| ≤ 1 / 2
  · -- Case |y - 1| ≤ 1/2: use t = π |y - 1| ∈ (0, π/2] and sin t ≤ t - t^3/6 + t^5/120
    set v : ℝ := |y - 1| with hv_def
    have hv_pos : 0 < v := abs_pos.mpr (sub_ne_zero.mpr hy1)
    have hsin_eq : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * v) := by
      rcases lt_or_gt_of_ne hy1 with hlt | hgt
      · have hv_eq : v = 1 - y := by
          rw [hv_def, abs_of_neg (by linarith)]; ring
        rw [hv_eq, mul_sub, mul_one, Real.sin_pi_sub, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      · have hv_eq : v = y - 1 := by
          rw [hv_def, abs_of_pos (by linarith)]
        have hsin_neg : Real.sin (Real.pi * y) ≤ 0 := by
          have h1 : Real.sin (Real.pi * (y - 1)) ≥ 0 :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
          have h2 : Real.pi * (y - 1) = Real.pi * y - Real.pi := by ring
          rw [h2, Real.sin_sub_pi] at h1
          linarith
        rw [hv_eq, mul_sub, mul_one, Real.sin_sub_pi, abs_of_nonpos hsin_neg]
    rw [hsin_eq]
    set t : ℝ := Real.pi * v with ht_def
    have ht_pos : 0 < t := mul_pos Real.pi_pos hv_pos
    have ht_le : t ≤ 1.6 := by nlinarith
    have hsin_ub : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := sin_le_quintic ht_pos.le
    have ht2 : t ^ 2 ≤ 2.56 := by nlinarith
    have hsin_lin : Real.sin t ≤ t * (1 - t ^ 2 / 7) := by
      have ht5 : t ^ 5 ≤ t ^ 3 * 2.56 := by
        rw [show t ^ 5 = t ^ 3 * t ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left ht2 (pow_nonneg ht_pos.le 3)
      have h3 : (0 : ℝ) ≤ t ^ 3 * (1 / 42 - 2.56 / 120) :=
        mul_nonneg (pow_nonneg ht_pos.le 3) (by norm_num)
      linarith
    have hv_abs : |y ^ 2 - 1| = v * (y + 1) := by
      have hfac : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
      rw [hfac, abs_mul, abs_of_pos (show (0 : ℝ) < y + 1 by linarith), ← hv_def]
    rw [hv_abs]
    have h1 : Real.sin t ≤ t * (1 - (9 / 7 : ℝ) * v ^ 2) := by
      have h9 : (9 : ℝ) * v ^ 2 ≤ t ^ 2 := by
        rw [ht_def, mul_pow]
        have hpi9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        exact mul_le_mul_of_nonneg_right hpi9 (sq_nonneg v)
      have hsub : t * (1 - t ^ 2 / 7) ≤ t * (1 - (9 / 7 : ℝ) * v ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      exact hsin_lin.trans hsub
    have hy_lo : (1 / 2 : ℝ) ≤ y := by
      rw [hv_def, abs_le] at hmid; linarith
    have hden3 : (7 / 4 : ℝ) ≤ 3 * y ^ 2 + 1 := by nlinarith
    have hid : 2 * y * (y + 1) = (3 * y ^ 2 + 1) - v ^ 2 := by
      have hv2 : v ^ 2 = (y - 1) ^ 2 := sq_abs (y - 1)
      linarith
    -- Goal: sin t * (3 y^2 + 1) < 2 * π * y * (v * (y + 1)) = t * (2 y (y + 1)) = t * ((3y^2+1) - v^2)
    have hgoal_rhs : 2 * Real.pi * y * (v * (y + 1)) = t * ((3 * y ^ 2 + 1) - v ^ 2) := by
      rw [ht_def, ← hid]; ring
    rw [hgoal_rhs]
    have hstep1 : Real.sin t * (3 * y ^ 2 + 1) ≤ t * (1 - (9 / 7 : ℝ) * v ^ 2) * (3 * y ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hstep2 : t * (1 - (9 / 7 : ℝ) * v ^ 2) * (3 * y ^ 2 + 1) < t * ((3 * y ^ 2 + 1) - v ^ 2) := by
      have hdiff : ((3 * y ^ 2 + 1) - v ^ 2) - (1 - (9 / 7 : ℝ) * v ^ 2) * (3 * y ^ 2 + 1) =
          v ^ 2 * ((9 / 7 : ℝ) * (3 * y ^ 2 + 1) - 1) := by ring
      have hpos : 0 < v ^ 2 * ((9 / 7 : ℝ) * (3 * y ^ 2 + 1) - 1) := by
        have : 0 < v ^ 2 := sq_pos_of_pos hv_pos
        nlinarith
      nlinarith
    exact lt_of_le_of_lt hstep1 hstep2
  · push_neg at hmid
    rw [lt_abs] at hmid
    rcases hmid with hhi | hlo
    · -- Case y > 3/2 (and y ≤ 2): use |sin(π y)| ≤ 1
      have hy_lo : 3 / 2 < y := by linarith
      have habs : |y ^ 2 - 1| = y ^ 2 - 1 := abs_of_pos (by nlinarith)
      rw [habs]
      have hsin1 : |Real.sin (Real.pi * y)| ≤ 1 := Real.abs_sin_le_one _
      have h1 : |Real.sin (Real.pi * y)| * (3 * y ^ 2 + 1) ≤ 3 * y ^ 2 + 1 := by
        have := mul_le_mul_of_nonneg_right hsin1 (show 0 ≤ 3 * y ^ 2 + 1 by positivity)
        linarith
      have h2 : 3 * y ^ 2 + 1 < 6 * y * (y ^ 2 - 1) := by
        have hid : 6 * y * (y ^ 2 - 1) - (3 * y ^ 2 + 1) =
            (y - 3 / 2) * (6 * y ^ 2 + 6 * y + 3) + 7 / 2 := by ring
        have hpos : 0 < (y - 3 / 2) * (6 * y ^ 2 + 6 * y + 3) :=
          mul_pos (by linarith) (by positivity)
        linarith
      have h3 : 6 * y * (y ^ 2 - 1) ≤ 2 * Real.pi * y * (y ^ 2 - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hy0.le) (by nlinarith)
      linarith
    · -- Case 0 < y < 1/2
      have hy_hi : y < 1 / 2 := by linarith
      have habs : |y ^ 2 - 1| = 1 - y ^ 2 := by
        rw [abs_of_neg (by nlinarith)]; ring
      rw [habs]
      by_cases hy4 : y ≤ 2 / 5
      · -- Use |sin(π y)| < π y
        have hsin_lt : |Real.sin (Real.pi * y)| < Real.pi * y := by
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))]
          exact Real.sin_lt (by positivity)
        have h1 : |Real.sin (Real.pi * y)| * (3 * y ^ 2 + 1) < Real.pi * y * (3 * y ^ 2 + 1) :=
          mul_lt_mul_of_pos_right hsin_lt (by positivity)
        have h2 : 3 * y ^ 2 + 1 ≤ 2 * (1 - y ^ 2) := by nlinarith
        have h3 : Real.pi * y * (3 * y ^ 2 + 1) ≤ Real.pi * y * (2 * (1 - y ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      · -- Case 2/5 < y < 1/2: use |sin(π y)| ≤ 1
        push_neg at hy4
        have hsin1 : |Real.sin (Real.pi * y)| ≤ 1 := Real.abs_sin_le_one _
        have h1 : |Real.sin (Real.pi * y)| * (3 * y ^ 2 + 1) ≤ 3 * y ^ 2 + 1 := by
          have := mul_le_mul_of_nonneg_right hsin1 (show 0 ≤ 3 * y ^ 2 + 1 by positivity)
          linarith
        have ha : (3 / 4 : ℝ) < 1 - y ^ 2 := by nlinarith
        have hb : 3 * y ^ 2 + 1 < (7 / 4 : ℝ) := by nlinarith
        have hc : 6 * (2 / 5 : ℝ) * (3 / 4) < 6 * y * (1 - y ^ 2) :=
          mul_lt_mul (by linarith) ha.le (by norm_num) (by linarith)
        have h3 : 6 * y * (1 - y ^ 2) ≤ 2 * Real.pi * y * (1 - y ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hy0.le) (by linarith)
        linarith

private lemma sin_pi_v_sq_bound {v : ℝ} (hv_sq_le : v ^ 2 ≤ 1 / 100) :
    Real.sin (Real.pi * v) ^ 2 ≤ Real.pi ^ 2 * v ^ 2 * (1 - (9 / 4 : ℝ) * v ^ 2) := by
  set s : ℝ := Real.pi * v with hs_def
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hv_abs : |v| ≤ 1 / 10 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have habs_s : |s| ≤ 0.32 := by
    rw [hs_def, abs_mul, abs_of_pos Real.pi_pos]
    calc Real.pi * |v| ≤ 3.15 * (1 / 10) := mul_le_mul hpi_hi.le hv_abs (abs_nonneg v) (by norm_num)
      _ ≤ 0.32 := by norm_num
  have hsin_abs : |Real.sin s| ≤ |s| * (1 - s ^ 2 / 7) := by
    have h1 : |Real.sin s| = Real.sin |s| := by
      rcases le_or_gt 0 s with hs0 | hs0
      · have hs_le : s ≤ Real.pi := by rw [abs_of_nonneg hs0] at habs_s; linarith
        rw [abs_of_nonneg hs0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs0 hs_le)]
      · have hns_le : -s ≤ Real.pi := by rw [abs_of_neg hs0] at habs_s; linarith
        have hsin_nn : 0 ≤ Real.sin (-s) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hns_le
        rw [abs_of_neg hs0, ← abs_of_nonneg hsin_nn, Real.sin_neg, abs_neg]
    rw [h1]
    have hq := sin_le_quintic (abs_nonneg s)
    have hs2 : |s| ^ 2 = s ^ 2 := sq_abs s
    have hs2_le : s ^ 2 ≤ 0.11 := by
      have : |s| ^ 2 ≤ (0.32 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) habs_s 2
      rw [hs2] at this; linarith
    have hdiff : |s| * (1 - s ^ 2 / 7) - (|s| - |s| ^ 3 / 6 + |s| ^ 5 / 120) =
        |s| * s ^ 2 * (1 / 42 - s ^ 2 / 120) := by
      have h3 : |s| ^ 3 = |s| * s ^ 2 := by rw [pow_succ, hs2, mul_comm]
      have h5 : |s| ^ 5 = |s| * s ^ 2 * s ^ 2 := by
        calc |s| ^ 5 = |s| * (|s| ^ 2) ^ 2 := by ring
          _ = |s| * s ^ 2 * s ^ 2 := by rw [hs2]; ring
      rw [h3, h5]; ring
    have hnn : 0 ≤ |s| * s ^ 2 * (1 / 42 - s ^ 2 / 120) :=
      mul_nonneg (mul_nonneg (abs_nonneg s) (sq_nonneg s)) (by linarith)
    linarith
  have hsq_sin : Real.sin s ^ 2 ≤ s ^ 2 * (1 - s ^ 2 / 7) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (Real.sin s)) hsin_abs 2
    simpa [sq_abs, mul_pow] using this
  have hs2_eq : s ^ 2 = Real.pi ^ 2 * v ^ 2 := by rw [hs_def]; ring
  have hfac : (1 - s ^ 2 / 7) ^ 2 ≤ 1 - (9 / 4 : ℝ) * v ^ 2 := by
    rw [hs2_eq]
    have hpi2_lo : (9.8 : ℝ) ≤ Real.pi ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14) hpi_lo.le 2
      linarith
    have hpi2_hi : Real.pi ^ 2 ≤ 10 := by
      have := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
      linarith
    have hv4 : v ^ 4 ≤ (1 / 100 : ℝ) * v ^ 2 := by
      have : v ^ 4 = v ^ 2 * v ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hv_sq_le (sq_nonneg v)
    have hstep : (1 - Real.pi ^ 2 * v ^ 2 / 7) ^ 2 =
        1 - (2 / 7) * Real.pi ^ 2 * v ^ 2 + (Real.pi ^ 2 / 7) ^ 2 * v ^ 4 := by ring
    rw [hstep]
    have hc1 : (28 / 10 : ℝ) * v ^ 2 ≤ (2 / 7) * Real.pi ^ 2 * v ^ 2 := by
      have : (28 / 10 : ℝ) ≤ (2 / 7) * Real.pi ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg v)
    have hc2 : (Real.pi ^ 2 / 7) ^ 2 * v ^ 4 ≤ 3 * ((1 / 100 : ℝ) * v ^ 2) := by
      have hbound : (Real.pi ^ 2 / 7) ^ 2 ≤ 3 := by
        have h1 : Real.pi ^ 2 / 7 ≤ 10 / 7 := by linarith
        have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi ^ 2 / 7) h1 2
        linarith
      have h3 : (Real.pi ^ 2 / 7) ^ 2 * v ^ 4 ≤ 3 * v ^ 4 :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      linarith
    linarith [sq_nonneg v]
  calc Real.sin s ^ 2
      ≤ s ^ 2 * (1 - s ^ 2 / 7) ^ 2 := hsq_sin
    _ ≤ s ^ 2 * (1 - (9 / 4 : ℝ) * v ^ 2) := mul_le_mul_of_nonneg_left hfac (sq_nonneg s)
    _ = Real.pi ^ 2 * v ^ 2 * (1 - (9 / 4 : ℝ) * v ^ 2) := by rw [hs2_eq]

private lemma factor1_sq_bound {u v : ℝ} (hu_nonneg : 0 ≤ u)
    (huv_le : u ^ 2 + v ^ 2 ≤ 1 / 100) (huv_pos : 0 < u ^ 2 + v ^ 2) :
    (1 - Real.exp (-(2 * Real.pi * u))) ^ 2 +
      4 * Real.exp (-(2 * Real.pi * u)) * Real.sin (Real.pi * v) ^ 2 ≤
    (1 - (3 / 2 : ℝ) * u - v ^ 2) ^ 2 * (4 * Real.pi ^ 2 * (u ^ 2 + v ^ 2)) := by
  have hu_le : u ≤ 1 / 10 := by
    have : u ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by linarith [sq_nonneg v]
    nlinarith
  have hv_sq_le : v ^ 2 ≤ 1 / 100 := by linarith [sq_nonneg u]
  set t : ℝ := 2 * Real.pi * u with ht_def
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_le : t ≤ 0.63 := by
    rw [ht_def]
    calc 2 * Real.pi * u ≤ 2 * 3.15 * (1 / 10) := by
          exact mul_le_mul (by linarith) hu_le hu_nonneg (by norm_num)
      _ = 0.63 := by norm_num
  have htu_hi : t ≤ 6.3 * u := by
    rw [ht_def]
    have : 2 * Real.pi ≤ 6.3 := by linarith
    exact mul_le_mul_of_nonneg_right this hu_nonneg
  have htu_lo : 6.28 * u ≤ t := by
    rw [ht_def]
    have : (6.28 : ℝ) ≤ 2 * Real.pi := by linarith
    exact mul_le_mul_of_nonneg_right this hu_nonneg
  have h1me_nonneg : 0 ≤ 1 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
  have h1me_le : 1 - Real.exp (-t) ≤ t * (1 - 2 * u) := by
    have hge := exp_neg_ge_cubic ht_nonneg
    have hsub : 1 - Real.exp (-t) ≤ t - t ^ 2 / 2 + t ^ 3 / 6 := by linarith
    have ht2_le : t ^ 2 ≤ 0.63 * t := by
      have : t ^ 2 = t * t := sq t
      rw [this]; exact mul_le_mul_of_nonneg_right ht_le ht_nonneg
    have hinner : 0 ≤ t / 2 - t ^ 2 / 6 - 2 * u := by linarith
    have hid : t * (1 - 2 * u) - (t - t ^ 2 / 2 + t ^ 3 / 6) =
        t * (t / 2 - t ^ 2 / 6 - 2 * u) := by ring
    linarith [mul_nonneg ht_nonneg hinner]
  have hterm1 : (1 - Real.exp (-t)) ^ 2 ≤ 4 * Real.pi ^ 2 * u ^ 2 * (1 - (36 / 10 : ℝ) * u) := by
    have hsq1 : (1 - Real.exp (-t)) ^ 2 ≤ (t * (1 - 2 * u)) ^ 2 :=
      pow_le_pow_left₀ h1me_nonneg h1me_le 2
    have hsq2 : (1 - 2 * u) ^ 2 ≤ 1 - (36 / 10 : ℝ) * u := by
      have : (1 - (36 / 10 : ℝ) * u) - (1 - 2 * u) ^ 2 = 4 * u * (1 / 10 - u) := by ring
      linarith [mul_nonneg (show 0 ≤ 4 * u by linarith) (show 0 ≤ 1 / 10 - u by linarith)]
    have ht2 : t ^ 2 = 4 * Real.pi ^ 2 * u ^ 2 := by rw [ht_def]; ring
    calc (1 - Real.exp (-t)) ^ 2
        ≤ t ^ 2 * (1 - 2 * u) ^ 2 := by simpa [mul_pow] using hsq1
      _ ≤ t ^ 2 * (1 - (36 / 10 : ℝ) * u) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg t)
      _ = 4 * Real.pi ^ 2 * u ^ 2 * (1 - (36 / 10 : ℝ) * u) := by rw [ht2]
  have hexp_le : Real.exp (-t) ≤ 1 - 4 * u := by
    have hq := exp_neg_le_quad ht_nonneg
    have ht2_le : t ^ 2 ≤ 0.63 * t := by
      have : t ^ 2 = t * t := sq t
      rw [this]; exact mul_le_mul_of_nonneg_right ht_le ht_nonneg
    linarith
  have hsin_sq : Real.sin (Real.pi * v) ^ 2 ≤ Real.pi ^ 2 * v ^ 2 * (1 - (9 / 4 : ℝ) * v ^ 2) :=
    sin_pi_v_sq_bound hv_sq_le
  have hterm2 : 4 * Real.exp (-t) * Real.sin (Real.pi * v) ^ 2 ≤
      4 * Real.pi ^ 2 * v ^ 2 * ((1 - 4 * u) * (1 - (9 / 4 : ℝ) * v ^ 2)) := by
    have h1 : Real.exp (-t) * Real.sin (Real.pi * v) ^ 2 ≤
        (1 - 4 * u) * (Real.pi ^ 2 * v ^ 2 * (1 - (9 / 4 : ℝ) * v ^ 2)) :=
      mul_le_mul hexp_le hsin_sq (sq_nonneg _) (by linarith)
    linarith
  have hcomb : u ^ 2 * (1 - (36 / 10 : ℝ) * u) + v ^ 2 * ((1 - 4 * u) * (1 - (9 / 4 : ℝ) * v ^ 2)) ≤
      (u ^ 2 + v ^ 2) * (1 - 3 * u - 2 * v ^ 2) := by
    have hdiff : (u ^ 2 + v ^ 2) * (1 - 3 * u - 2 * v ^ 2) -
        (u ^ 2 * (1 - (36 / 10 : ℝ) * u) + v ^ 2 * ((1 - 4 * u) * (1 - (9 / 4 : ℝ) * v ^ 2))) =
        (3 / 5 : ℝ) * u ^ 3 + (1 / 4 : ℝ) * v ^ 4 + u * v ^ 2 * (1 - 2 * u - 9 * v ^ 2) := by
      ring
    have h1 : 0 ≤ u ^ 3 := pow_nonneg hu_nonneg 3
    have h2 : 0 ≤ v ^ 4 := by positivity
    have h3 : 0 ≤ u * v ^ 2 * (1 - 2 * u - 9 * v ^ 2) :=
      mul_nonneg (mul_nonneg hu_nonneg (sq_nonneg v)) (by linarith)
    linarith
  have hsq_expand : 1 - 3 * u - 2 * v ^ 2 ≤ (1 - (3 / 2 : ℝ) * u - v ^ 2) ^ 2 := by
    have : (1 - (3 / 2 : ℝ) * u - v ^ 2) ^ 2 - (1 - 3 * u - 2 * v ^ 2) =
        ((3 / 2 : ℝ) * u + v ^ 2) ^ 2 := by ring
    linarith [sq_nonneg ((3 / 2 : ℝ) * u + v ^ 2)]
  have hpi2_pos : 0 < 4 * Real.pi ^ 2 := by positivity
  calc (1 - Real.exp (-t)) ^ 2 + 4 * Real.exp (-t) * Real.sin (Real.pi * v) ^ 2
      ≤ 4 * Real.pi ^ 2 * (u ^ 2 * (1 - (36 / 10 : ℝ) * u) +
          v ^ 2 * ((1 - 4 * u) * (1 - (9 / 4 : ℝ) * v ^ 2))) := by linarith
    _ ≤ 4 * Real.pi ^ 2 * ((u ^ 2 + v ^ 2) * (1 - 3 * u - 2 * v ^ 2)) :=
          mul_le_mul_of_nonneg_left hcomb hpi2_pos.le
    _ ≤ 4 * Real.pi ^ 2 * ((u ^ 2 + v ^ 2) * (1 - (3 / 2 : ℝ) * u - v ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq_expand huv_pos.le) hpi2_pos.le
    _ = (1 - (3 / 2 : ℝ) * u - v ^ 2) ^ 2 * (4 * Real.pi ^ 2 * (u ^ 2 + v ^ 2)) := by ring

private lemma whBeta_near_I {z : ℂ} (hre : z.re ≤ 0) (hzI : z ≠ Complex.I)
    (hnear : ‖z - Complex.I‖ ≤ 1 / 10) :
    ‖whBeta z‖ ≤ 1 - OMA.S_arxiv_2407_06929.pd z Complex.I := by
  set w : ℂ := z - Complex.I with hw_def
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hzI
  have hz_eq : z = Complex.I + w := by rw [hw_def]; ring
  have hw_norm : ‖w‖ ≤ 1 / 10 := hnear
  have hz0 : z ≠ 0 := by
    intro h
    have : ‖w‖ = 1 := by rw [hw_def, h, zero_sub, norm_neg, Complex.norm_I]
    linarith
  have hzsq : z ^ 2 + 1 ≠ 0 := by
    have hfac : z ^ 2 + 1 = w * (w + 2 * Complex.I) := by
      rw [hz_eq]; linear_combination Complex.I_sq
    rw [hfac]
    refine mul_ne_zero hw_ne ?_
    intro h
    have : ‖w‖ = 2 := by
      have hw2 : w = -(2 * Complex.I) := eq_neg_of_add_eq_zero_left h
      rw [hw2, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    linarith
  -- Factor whBeta(I + w) = ((exp(2π w) - 1) / (2π w)) * (1 + w^2 / (2 (w + I)(w + 2I)))
  have hfactor : whBeta z =
      ((Complex.exp (2 * Real.pi * w) - 1) / (2 * Real.pi * w)) *
        (1 + w ^ 2 / (2 * (w + Complex.I) * (w + 2 * Complex.I))) := by
    rw [whBeta_closed hz0 hzsq]
    have hexp_shift : Complex.exp (2 * Real.pi * z) = Complex.exp (2 * Real.pi * w) := by
      rw [hz_eq, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    rw [hexp_shift]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw1 : w + Complex.I ≠ 0 := by rwa [show w + Complex.I = z by rw [hz_eq]; ring]
    have hw2 : w + 2 * Complex.I ≠ 0 := by
      intro h
      have : z ^ 2 + 1 = 0 := by
        rw [hz_eq]
        linear_combination w * h + Complex.I_sq
      exact hzsq this
    have hzsq_eq : z ^ 2 + 1 = w * (w + 2 * Complex.I) := by
      rw [hz_eq]; linear_combination Complex.I_sq
    have hpoly : 3 * z ^ 2 - 1 = 2 * (w + Complex.I) * (w + 2 * Complex.I) + w ^ 2 := by
      rw [hz_eq]; linear_combination -Complex.I_sq
    rw [hpoly, hzsq_eq, show z = w + Complex.I by rw [hz_eq]; ring]
    field_simp [hpi, hw_ne, hw1, hw2]
    ring
  rw [hfactor, norm_mul]
  set u : ℝ := -w.re with hu_def
  set v : ℝ := w.im with hv_def
  have hu_nonneg : 0 ≤ u := by
    rw [hu_def, hw_def]; simp; linarith
  have hw_sq : u ^ 2 + v ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hu_def, hv_def]; ring
  have huv_le : u ^ 2 + v ^ 2 ≤ 1 / 100 := by nlinarith [norm_nonneg w]
  have hu_le : u ≤ 1 / 10 := by nlinarith [sq_nonneg v]
  have hv_sq_le : v ^ 2 ≤ 1 / 100 := by nlinarith [sq_nonneg u]
  have huv_pos : 0 < u ^ 2 + v ^ 2 := by
    rw [hw_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  -- Factor 2 bound: ‖1 + w^2 / (2 (w+I)(w+2I))‖ ≤ 1 + (2/5) * (u^2 + v^2)
  have hf2 : ‖(1 : ℂ) + w ^ 2 / (2 * (w + Complex.I) * (w + 2 * Complex.I))‖ ≤
      1 + (2 / 5 : ℝ) * (u ^ 2 + v ^ 2) := by
    have h1 : (9 / 10 : ℝ) ≤ ‖w + Complex.I‖ := by
      have := norm_sub_norm_le Complex.I (-w)
      simp only [sub_neg_eq_add, Complex.norm_I, norm_neg] at this
      rw [add_comm] at this
      linarith
    have h2 : (19 / 10 : ℝ) ≤ ‖w + 2 * Complex.I‖ := by
      have := norm_sub_norm_le (2 * Complex.I) (-w)
      simp only [sub_neg_eq_add, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        norm_neg] at this
      rw [add_comm] at this
      linarith
    have hden_ge : (5 / 2 : ℝ) ≤ ‖(2 : ℂ) * (w + Complex.I) * (w + 2 * Complex.I)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      nlinarith
    have hfrac : ‖w ^ 2 / (2 * (w + Complex.I) * (w + 2 * Complex.I))‖ ≤
        (2 / 5 : ℝ) * (u ^ 2 + v ^ 2) := by
      rw [norm_div, norm_pow, ← hw_sq, div_le_iff₀ (by linarith)]
      nlinarith
    calc ‖(1 : ℂ) + w ^ 2 / (2 * (w + Complex.I) * (w + 2 * Complex.I))‖
        ≤ ‖(1 : ℂ)‖ + ‖w ^ 2 / (2 * (w + Complex.I) * (w + 2 * Complex.I))‖ := norm_add_le _ _
      _ ≤ 1 + (2 / 5 : ℝ) * (u ^ 2 + v ^ 2) := by rw [norm_one]; linarith
  -- Factor 1 bound: ‖(exp(2π w) - 1) / (2π w)‖ ≤ 1 - (3/2) u - v^2
  have hf1 : ‖(Complex.exp (2 * Real.pi * w) - 1) / (2 * Real.pi * w)‖ ≤
      1 - (3 / 2 : ℝ) * u - v ^ 2 := by
    have hrhs_nonneg : 0 ≤ 1 - (3 / 2 : ℝ) * u - v ^ 2 := by linarith
    suffices hsq : ‖(Complex.exp (2 * Real.pi * w) - 1) / (2 * Real.pi * w)‖ ^ 2 ≤
        (1 - (3 / 2 : ℝ) * u - v ^ 2) ^ 2 by
      nlinarith [norm_nonneg ((Complex.exp (2 * Real.pi * w) - 1) / (2 * Real.pi * w))]
    rw [norm_div, div_pow]
    have hden_sq : ‖(2 : ℂ) * Real.pi * w‖ ^ 2 = 4 * Real.pi ^ 2 * (u ^ 2 + v ^ 2) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, mul_pow, mul_pow, ← hw_sq]
      ring
    rw [hden_sq]
    have hden_pos : 0 < 4 * Real.pi ^ 2 * (u ^ 2 + v ^ 2) := by positivity
    rw [div_le_iff₀ hden_pos]
    -- Compute ‖exp(2π w) - 1‖^2 = (1 - exp(-2π u))^2 + 4 * exp(-2π u) * sin(π v)^2
    set t : ℝ := 2 * Real.pi * u with ht_def
    set s : ℝ := Real.pi * v with hs_def
    have hnum_sq : ‖Complex.exp (2 * Real.pi * w) - 1‖ ^ 2 =
        (1 - Real.exp (-t)) ^ 2 + 4 * Real.exp (-t) * Real.sin s ^ 2 := by
      have hw_re : (2 * Real.pi * w).re = -t := by
        rw [ht_def, hu_def]; simp
      have hw_im : (2 * Real.pi * w).im = 2 * s := by
        rw [hs_def, hv_def]; simp; ring
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
        Complex.exp_re, Complex.exp_im, hw_re, hw_im]
      have hsc : Real.cos (2 * s) ^ 2 + Real.sin (2 * s) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * s)
      have hcos2 : Real.cos (2 * s) = 1 - 2 * Real.sin s ^ 2 := by
        linarith [Real.cos_two_mul' s, Real.cos_sq_add_sin_sq s]
      linear_combination Real.exp (-t) ^ 2 * hsc - 2 * Real.exp (-t) * hcos2
    rw [hnum_sq]
    exact factor1_sq_bound hu_nonneg huv_le huv_pos
  -- Multiply factor 1 and factor 2 bounds and compare with 1 - pd z I
  have hprod : ‖(Complex.exp (2 * Real.pi * w) - 1) / (2 * Real.pi * w)‖ *
      ‖(1 : ℂ) + w ^ 2 / (2 * (w + Complex.I) * (w + 2 * Complex.I))‖ ≤
      (1 - (3 / 2 : ℝ) * u - v ^ 2) * (1 + (2 / 5 : ℝ) * (u ^ 2 + v ^ 2)) :=
    mul_le_mul hf1 hf2 (norm_nonneg _) (by linarith)
  have hpoly : (1 - (3 / 2 : ℝ) * u - v ^ 2) * (1 + (2 / 5 : ℝ) * (u ^ 2 + v ^ 2)) ≤
      1 - u - (1 / 2 : ℝ) * v ^ 2 := by
    have hdiff : (1 - u - (1 / 2 : ℝ) * v ^ 2) -
        (1 - (3 / 2 : ℝ) * u - v ^ 2) * (1 + (2 / 5 : ℝ) * (u ^ 2 + v ^ 2)) =
        u * (1 / 2 - (2 / 5 : ℝ) * u) + (1 / 10 : ℝ) * v ^ 2 +
          ((3 / 2 : ℝ) * u + v ^ 2) * ((2 / 5 : ℝ) * (u ^ 2 + v ^ 2)) := by ring
    have h1 : 0 ≤ u * (1 / 2 - (2 / 5 : ℝ) * u) := mul_nonneg hu_nonneg (by linarith)
    have h2 : 0 ≤ ((3 / 2 : ℝ) * u + v ^ 2) * ((2 / 5 : ℝ) * (u ^ 2 + v ^ 2)) := by
      have : 0 ≤ (3 / 2 : ℝ) * u + v ^ 2 := by nlinarith [sq_nonneg v]
      positivity
    linarith [sq_nonneg v]
  have hpd : OMA.S_arxiv_2407_06929.pd z Complex.I ≤ u + (1 / 2 : ℝ) * v ^ 2 := by
    unfold OMA.S_arxiv_2407_06929.pd
    rw [← hw_def, show |w.re| = u by rw [hu_def, abs_of_nonpos (by linarith)],
      show |w.im| ^ 2 = v ^ 2 by rw [hv_def, sq_abs]]
    have halpha : (2 * Real.pi ^ 2 - 3) / (12 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
      nlinarith
    nlinarith [sq_nonneg v]
  linarith

private lemma whBeta_lt_one_left_half {z : ℂ} (hre : z.re ≤ 0)
    (hI : z ≠ Complex.I) (hmI : z ≠ -Complex.I) : ‖whBeta z‖ < 1 := by
  by_cases hre_far : z.re ≤ -1 / 2
  · exact (whBeta_norm_le_of_re_le_neg hre_far).trans_lt (by norm_num)
  push_neg at hre_far
  by_cases him_far : 2 ≤ |z.im|
  · have hnorm : 2 ≤ ‖z‖ := him_far.trans (Complex.abs_im_le_norm z)
    exact (whBeta_norm_le_of_large hre hnorm).trans_lt (by norm_num)
  push_neg at him_far
  by_cases hre0 : z.re = 0
  · -- Purely imaginary z = I * y with |y| < 2, y ≠ ±1
    by_cases hy0 : z.im = 0
    · have hz0 : z = 0 := Complex.ext hre0 hy0
      rw [hz0, whBeta_zero]
      norm_num
    · rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
      · have hconj : starRingEnd ℂ z = Complex.I * ((-z.im : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hre0]
        have hnorm_eq : ‖whBeta z‖ = ‖whBeta (starRingEnd ℂ z)‖ := by
          rw [whBeta_conj, Complex.norm_conj]
        rw [hnorm_eq, hconj]
        apply whBeta_imag_lt_one (by linarith) (by rw [abs_lt] at him_far; linarith)
        intro h; apply hmI
        apply Complex.ext <;> simp [hre0]; linarith
      · have hz_eq : z = Complex.I * (z.im : ℂ) := by
          apply Complex.ext <;> simp [hre0]
        rw [hz_eq]
        apply whBeta_imag_lt_one hy_pos (by rw [abs_lt] at him_far; linarith)
        intro h; apply hI
        apply Complex.ext <;> simp [hre0, h]
  · -- Interior of U = (-1/2, 0) × (-2, 2): apply Maximum Modulus Principle
    set U : Set ℂ := {w : ℂ | -1 / 2 < w.re ∧ w.re < 0 ∧ -2 < w.im ∧ w.im < 2}
    have hU_eq : U = Complex.equivRealProdCLM.toHomeomorph ⁻¹'
        (Set.Ioo (-1 / 2 : ℝ) 0 ×ˢ Set.Ioo (-2 : ℝ) 2) := by
      ext w
      simp only [U, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo,
        ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply]
      tauto
    have hU_open : IsOpen U := by
      rw [hU_eq]
      exact (isOpen_Ioo.prod isOpen_Ioo).preimage Complex.equivRealProdCLM.continuous
    have hU_bdd : Bornology.IsBounded U := by
      refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨3, fun w hw => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, norm_nonneg w]
    have hU_conv : Convex ℝ U := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      have h1 := hw₁.1; have h2 := hw₁.2.1; have h3 := hw₁.2.2.1; have h4 := hw₁.2.2.2
      have k1 := hw₂.1; have k2 := hw₂.2.1; have k3 := hw₂.2.2.1; have k4 := hw₂.2.2.2
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
        (rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith)
    have hU_cl : closure U ⊆ {w : ℂ | -1 / 2 ≤ w.re ∧ w.re ≤ 0 ∧ -2 ≤ w.im ∧ w.im ≤ 2} := by
      refine closure_minimal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩) ?_
      have hcl_eq : {w : ℂ | -1 / 2 ≤ w.re ∧ w.re ≤ 0 ∧ -2 ≤ w.im ∧ w.im ≤ 2} =
          Complex.equivRealProdCLM.toHomeomorph ⁻¹'
            (Set.Icc (-1 / 2 : ℝ) 0 ×ˢ Set.Icc (-2 : ℝ) 2) := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
          ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply]
        tauto
      rw [hcl_eq]
      exact (isClosed_Icc.prod isClosed_Icc).preimage Complex.equivRealProdCLM.continuous
    have hfront_le : ∀ w ∈ frontier U, ‖whBeta w‖ ≤ 1 := by
      intro w hw
      have hcl := hU_cl hw.1
      have hnotU : w ∉ U := by
        have h2 := hw.2
        rw [hU_open.interior_eq] at h2
        exact h2
      by_cases h1 : w.re = -1 / 2
      · exact (whBeta_norm_le_of_re_le_neg (by linarith)).trans (by norm_num)
      by_cases h2 : w.im = 2
      · have hn : 2 ≤ ‖w‖ := by
          have := Complex.abs_im_le_norm w; rw [h2, abs_of_pos (by norm_num)] at this; exact this
        exact (whBeta_norm_le_of_large hcl.2.1 hn).trans (by norm_num)
      by_cases h3 : w.im = -2
      · have hn : 2 ≤ ‖w‖ := by
          have := Complex.abs_im_le_norm w; rw [h3] at this; norm_num at this; exact this
        exact (whBeta_norm_le_of_large hcl.2.1 hn).trans (by norm_num)
      have hre_zero : w.re = 0 := by
        by_contra h4
        apply hnotU
        exact ⟨lt_of_le_of_ne hcl.1 (Ne.symm h1), lt_of_le_of_ne hcl.2.1 h4,
          lt_of_le_of_ne hcl.2.2.1 (Ne.symm h3), lt_of_le_of_ne hcl.2.2.2 h2⟩
      by_cases hwI : w = Complex.I
      · rw [hwI, whBeta_I, norm_one]
      by_cases hwmI : w = -Complex.I
      · have hconj : starRingEnd ℂ w = Complex.I := by rw [hwmI]; simp
        rw [← Complex.norm_conj, ← whBeta_conj, hconj, whBeta_I, norm_one]
      by_cases hw0 : w.im = 0
      · have : w = 0 := Complex.ext hre_zero hw0
        rw [this, whBeta_zero]; norm_num
      rcases lt_or_gt_of_ne hw0 with hneg | hpos
      · have hconj : starRingEnd ℂ w = Complex.I * ((-w.im : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hre_zero]
        rw [← Complex.norm_conj, ← whBeta_conj, hconj]
        refine (whBeta_imag_lt_one (by linarith) (by linarith [hcl.2.2.1]) ?_).le
        intro h; apply hwmI; apply Complex.ext <;> simp [hre_zero]; linarith
      · have hweq : w = Complex.I * (w.im : ℂ) := by
          apply Complex.ext <;> simp [hre_zero]
        rw [hweq]
        refine (whBeta_imag_lt_one hpos hcl.2.2.2 ?_).le
        intro h; apply hwI; apply Complex.ext <;> simp [hre_zero, h]
    have hcl_le : ∀ w ∈ closure U, ‖whBeta w‖ ≤ 1 := fun w hw =>
      Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd
        whBeta_differentiable.diffContOnCl hfront_le hw
    have hzU : z ∈ U := by
      rw [abs_lt] at him_far
      exact ⟨hre_far, lt_of_le_of_ne hre hre0, him_far.1, him_far.2⟩
    have hz_le : ‖whBeta z‖ ≤ 1 := hcl_le z (subset_closure hzU)
    refine lt_of_le_of_ne hz_le ?_
    intro hzeq
    have hmax : IsMaxOn (norm ∘ whBeta) U z := fun w hw => by
      simp only [Function.comp_apply, hzeq]
      exact hcl_le w (subset_closure hw)
    have hconst := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
      hU_conv.isPreconnected hU_open whBeta_differentiable.diffContOnCl hzU hmax
    have h0cl : (0 : ℂ) ∈ closure U := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨((-min (ε / 2) (1 / 4) : ℝ) : ℂ), ?_, ?_⟩
      · refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;> simp
        · linarith [min_le_right (ε / 2) (1 / 4)]
        · positivity
      · rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity)]
        exact (min_le_left _ _).trans_lt (by linarith)
    have h0eq : whBeta 0 = whBeta z := hconst h0cl
    have : ‖whBeta 0‖ = 1 := by rw [h0eq, hzeq]
    rw [whBeta_zero] at this
    norm_num at this

private lemma exists_universal_delta :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ z : ℂ, z.re ≤ 0 → z ≠ Complex.I → z ≠ -Complex.I →
        ‖whBeta z‖ ≤
          max (1 - min (OMA.S_arxiv_2407_06929.pd z Complex.I)
            (OMA.S_arxiv_2407_06929.pd z (-Complex.I))) (1 - δ) := by
  set K : Set ℂ :=
    {z : ℂ | -1 / 2 ≤ z.re ∧ z.re ≤ 0 ∧ 0 ≤ z.im ∧ z.im ≤ 2 ∧ 1 / 10 ≤ ‖z - Complex.I‖}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {z : ℂ | -1 / 2 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ 0} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h4 : IsClosed {z : ℂ | z.im ≤ 2} := isClosed_le Complex.continuous_im continuous_const
    have h5 : IsClosed {z : ℂ | 1 / 10 ≤ ‖z - Complex.I‖} :=
      isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hK_bdd : Bornology.IsBounded K := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨3, fun z hz => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, norm_nonneg z]
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := ⟨0, by simp [K]; norm_num⟩
  obtain ⟨z₀, hz₀K, hz₀max⟩ := hK_compact.exists_isMaxOn hK_ne
    (continuous_norm.comp whBeta_differentiable.continuous).continuousOn
  have hz₀_lt : ‖whBeta z₀‖ < 1 := by
    apply whBeta_lt_one_left_half hz₀K.2.1
    · intro h; have := hz₀K.2.2.2.2; rw [h, sub_self, norm_zero] at this; linarith
    · intro h; have := hz₀K.2.2.1; rw [h] at this; simp at this; linarith
  refine ⟨min (1 / 10) ((1 - ‖whBeta z₀‖) / 2), ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (by linarith)
  · exact (min_le_left _ _).trans_lt (by norm_num)
  · intro z hre hzI hzmI
    -- Reduce to 0 ≤ z.im by conjugate symmetry
    suffices hpos_im : ∀ w : ℂ, w.re ≤ 0 → 0 ≤ w.im → w ≠ Complex.I →
        ‖whBeta w‖ ≤ max (1 - OMA.S_arxiv_2407_06929.pd w Complex.I)
          (1 - min (1 / 10) ((1 - ‖whBeta z₀‖) / 2)) by
      rcases le_or_gt 0 z.im with him | him
      · have hpd_min : min (OMA.S_arxiv_2407_06929.pd z Complex.I)
            (OMA.S_arxiv_2407_06929.pd z (-Complex.I)) =
            OMA.S_arxiv_2407_06929.pd z Complex.I := by
          apply min_eq_left
          unfold OMA.S_arxiv_2407_06929.pd
          simp only [sub_neg_eq_add, Complex.sub_re, Complex.sub_im, Complex.add_re,
            Complex.add_im, Complex.I_re, Complex.I_im, sub_zero, add_zero]
          have halpha : 0 ≤ (2 * Real.pi ^ 2 - 3) / (12 * Real.pi) :=
            div_nonneg (by nlinarith [Real.pi_gt_three]) (by positivity)
          have hsq : |z.im - 1| ^ 2 ≤ |z.im + 1| ^ 2 := by
            rw [sq_abs, sq_abs]; nlinarith
          nlinarith
        rw [hpd_min]
        exact hpos_im z hre him hzI
      · have hpd_min : min (OMA.S_arxiv_2407_06929.pd z Complex.I)
            (OMA.S_arxiv_2407_06929.pd z (-Complex.I)) =
            OMA.S_arxiv_2407_06929.pd (starRingEnd ℂ z) Complex.I := by
          have h1 : OMA.S_arxiv_2407_06929.pd z (-Complex.I) =
              OMA.S_arxiv_2407_06929.pd (starRingEnd ℂ z) Complex.I := by
            unfold OMA.S_arxiv_2407_06929.pd
            simp only [sub_neg_eq_add, Complex.sub_re, Complex.sub_im, Complex.add_re,
              Complex.add_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
              sub_zero, add_zero]
            rw [show -z.im - 1 = -(z.im + 1) by ring, abs_neg]
          rw [← h1]
          apply min_eq_right
          unfold OMA.S_arxiv_2407_06929.pd
          simp only [sub_neg_eq_add, Complex.sub_re, Complex.sub_im, Complex.add_re,
            Complex.add_im, Complex.I_re, Complex.I_im, sub_zero, add_zero]
          have halpha : 0 ≤ (2 * Real.pi ^ 2 - 3) / (12 * Real.pi) :=
            div_nonneg (by nlinarith [Real.pi_gt_three]) (by positivity)
          have hsq : |z.im + 1| ^ 2 ≤ |z.im - 1| ^ 2 := by
            rw [sq_abs, sq_abs]; nlinarith
          nlinarith
        rw [hpd_min, ← Complex.norm_conj, ← whBeta_conj]
        apply hpos_im (starRingEnd ℂ z) (by simp [hre]) (by simp; linarith)
        intro h; apply hzmI
        have := congrArg (starRingEnd ℂ) h
        simpa using this
    intro w hwre hwim hwI
    by_cases hnear : ‖w - Complex.I‖ ≤ 1 / 10
    · exact (whBeta_near_I hwre hwI hnear).trans (le_max_left _ _)
    push_neg at hnear
    refine le_trans ?_ (le_max_right _ _)
    by_cases hre_far : w.re ≤ -1 / 2
    · exact (whBeta_norm_le_of_re_le_neg hre_far).trans
        (by linarith [min_le_left (1 / 10 : ℝ) ((1 - ‖whBeta z₀‖) / 2)])
    push_neg at hre_far
    by_cases him_far : 2 ≤ w.im
    · have hnorm : 2 ≤ ‖w‖ := by
        have := Complex.abs_im_le_norm w; rw [abs_of_nonneg hwim] at this; linarith
      exact (whBeta_norm_le_of_large hwre hnorm).trans
        (by linarith [min_le_left (1 / 10 : ℝ) ((1 - ‖whBeta z₀‖) / 2)])
    push_neg at him_far
    have hwK : w ∈ K := ⟨hre_far.le, hwre, hwim, him_far.le, hnear.le⟩
    have hle : ‖whBeta w‖ ≤ ‖whBeta z₀‖ := hz₀max hwK
    have hmin : min (1 / 10 : ℝ) ((1 - ‖whBeta z₀‖) / 2) ≤ (1 - ‖whBeta z₀‖) / 2 :=
      min_le_right _ _
    linarith

/-! ### Scaled WaveHoltz integrals on `[0, 2π / ω]` -/

private lemma integral_exp_scaled (ω : ℝ) (hω : 0 < ω) (lam : ℂ) :
    ((2 : ℝ) / (2 * Real.pi / ω) : ℝ) •
      (∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        (Real.cos (ω * t) - 1 / 4 : ℝ) • Complex.exp (lam * (t : ℂ))) =
      whBeta (lam / (ω : ℂ)) := by
  have hcoef : ((2 : ℝ) / (2 * Real.pi / ω) : ℝ) = ω / Real.pi := by
    field_simp [hω.ne', Real.pi_ne_zero]
  rw [hcoef, Complex.real_smul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun s : ℝ => ((Real.cos s - 1 / 4 : ℝ) : ℂ) * Complex.exp ((lam / (ω : ℂ)) * (s : ℂ)))
    (a := (0 : ℝ)) (b := 2 * Real.pi / ω) hω.ne'
  have htop : ω * (2 * Real.pi / ω) = 2 * Real.pi := mul_div_cancel₀ _ hω.ne'
  rw [mul_zero, htop] at hsub
  have hcongr : (∫ t in (0 : ℝ)..(2 * Real.pi / ω),
      (Real.cos (ω * t) - 1 / 4 : ℝ) • Complex.exp (lam * (t : ℂ))) =
      ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        ((Real.cos (ω * t) - 1 / 4 : ℝ) : ℂ) * Complex.exp ((lam / (ω : ℂ)) * ((ω * t : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Complex.real_smul]
    congr 2
    push_cast
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    field_simp [hωc]
  rw [hcongr, hsub, Complex.real_smul]
  unfold whBeta
  set J : ℂ := ∫ x in (0 : ℝ)..(2 * Real.pi),
    ((Real.cos x - 1 / 4 : ℝ) : ℂ) * Complex.exp ((lam / (ω : ℂ)) * (x : ℂ))
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hωc, hpic]

/-! ### Coordinatewise monotonicity of `WithLp` norms -/

private lemma withLp_norm_mono_mul {m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ} (hr : 0 ≤ r)
    (c v : Fin m → ℂ) (hc : ∀ j, ‖c j‖ ≤ r) :
    ‖WithLp.toLp p (fun j => c j * v j)‖ ≤ r * ‖WithLp.toLp p v‖ := by
  by_cases hp : p = ⊤
  · subst hp
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun j => ?_) (mul_nonneg hr (Real.iSup_nonneg fun j => norm_nonneg _))
    change ‖c j * v j‖ ≤ r * ⨆ i : Fin m, ‖v i‖
    rw [norm_mul]
    exact mul_le_mul (hc j) (le_ciSup (f := fun i : Fin m => ‖v i‖) (Set.finite_range _).bddAbove j)
      (norm_nonneg _) hr
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by
      have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one h1)) hp
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    have hsum : ∑ j : Fin m, ‖c j * v j‖ ^ p.toReal ≤
        r ^ p.toReal * ∑ j : Fin m, ‖v j‖ ^ p.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hc j) hp0.le) (by positivity)
    calc (∑ j : Fin m, ‖c j * v j‖ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (r ^ p.toReal * ∑ j : Fin m, ‖v j‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum (by positivity)
      _ = (r ^ p.toReal) ^ (1 / p.toReal) *
            (∑ j : Fin m, ‖v j‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      _ = r * (∑ j : Fin m, ‖v j‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul hr, mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma opNorm_mulVec_le {m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    ‖WithLp.toLp p (M.mulVec v)‖ ≤
      OMA.S_arxiv_2407_06929.opNorm p M * ‖WithLp.toLp p v‖ := by
  unfold OMA.S_arxiv_2407_06929.opNorm
  set L := LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv p ℂ (Fin m → ℂ)).symm.toLinearMap ∘ₗ Matrix.toLin' M ∘ₗ
      (WithLp.linearEquiv p ℂ (Fin m → ℂ)).toLinearMap)
  have happ : L (WithLp.toLp p v) = WithLp.toLp p (M.mulVec v) := rfl
  rw [← happ]
  exact L.le_opNorm (WithLp.toLp p v)

end OMA.P_arxiv_2407_06929

open OMA.P_arxiv_2407_06929

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_06929.main := by
  obtain ⟨δ, hδ0, hδ1, hβ_bound⟩ := exists_universal_delta
  refine ⟨δ, hδ0, hδ1, ?_⟩
  intro m R Λ F ω hω hR hΛre hΛne wstar hwstar W what hW0 hWderiv hwhat
  -- Invertibility of R
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRdet
  have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRdet
  -- Eigen-coordinates e n = R⁻¹ * (what n - wstar)
  set A : Matrix (Fin m) (Fin m) ℂ := R * Matrix.diagonal Λ * R⁻¹
  set e : ℕ → Fin m → ℂ := fun n => R⁻¹.mulVec (what n - wstar)
  set u : ℕ → ℝ → Fin m → ℂ := fun n t =>
    R⁻¹.mulVec (W n t - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • wstar)
  -- Step 1: Solve the decoupled scalar ODE for each coordinate j
  have hu_sol : ∀ n t j, u n t j = Complex.exp (Λ j * (t : ℂ)) * e n j := by
    intro n t j
    have hdiff_W : ∀ s, HasDerivAt (fun τ => W n τ - Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) • wstar)
        (A.mulVec (W n s - Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) • wstar)) s := by
      intro s
      have h1 := hWderiv n s
      have hid : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have hexp : HasDerivAt (fun τ : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))
          (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * (Complex.I * (ω : ℂ))) s := by
        have ha : HasDerivAt (fun τ : ℝ => Complex.I * (ω : ℂ) * (τ : ℂ))
            (Complex.I * (ω : ℂ)) s := by
          simpa using hid.const_mul (Complex.I * (ω : ℂ))
        exact ha.cexp
      have h2 : HasDerivAt (fun τ : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) • wstar)
          ((Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * (Complex.I * (ω : ℂ))) • wstar) s :=
        hexp.smul_const wstar
      have hsub := h1.sub h2
      have hder_eq :
          A.mulVec (W n s) - Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) • F -
            (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * (Complex.I * (ω : ℂ))) • wstar =
          A.mulVec (W n s - Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) • wstar) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
        have hsmul : (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * (Complex.I * (ω : ℂ))) • wstar =
            Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) • ((Complex.I * (ω : ℂ)) • wstar) :=
          mul_smul _ _ _
        rw [hsmul, hwstar, smul_sub]
        abel
      rw [hder_eq] at hsub
      exact hsub
    have hdiff_u : ∀ s, HasDerivAt (fun τ => u n τ j) (Λ j * u n s j) s := by
      intro s
      have hcoord : ∀ k, HasDerivAt
          (fun τ => (W n τ - Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) • wstar) k)
          ((A.mulVec (W n s - Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) • wstar)) k) s :=
        fun k => hasDerivAt_pi.mp (hdiff_W s) k
      have hsum : HasDerivAt
          (fun τ => ∑ k : Fin m, R⁻¹ j k * (W n τ - Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) • wstar) k)
          (∑ k : Fin m, R⁻¹ j k * (A.mulVec (W n s - Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) • wstar)) k) s :=
        HasDerivAt.fun_sum fun k _ => (hcoord k).const_mul (R⁻¹ j k)
      have hsimp : (∑ k : Fin m, R⁻¹ j k *
          (A.mulVec (W n s - Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) • wstar)) k) =
          Λ j * u n s j := by
        change (R⁻¹.mulVec (A.mulVec (W n s - Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) • wstar))) j =
          Λ j * u n s j
        rw [Matrix.mulVec_mulVec]
        have hRA : R⁻¹ * A = Matrix.diagonal Λ * R⁻¹ := by
          simp only [A, ← Matrix.mul_assoc, hRinvR, Matrix.one_mul]
        rw [hRA, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      rw [hsimp] at hsum
      exact hsum
    have hconst_deriv : ∀ s, HasDerivAt (fun τ : ℝ => Complex.exp (-(Λ j * (τ : ℂ))) * u n τ j) 0 s := by
      intro s
      have hid : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have hexp : HasDerivAt (fun τ : ℝ => Complex.exp (-(Λ j * (τ : ℂ))))
          (Complex.exp (-(Λ j * (s : ℂ))) * (-Λ j)) s := by
        have ha : HasDerivAt (fun τ : ℝ => -(Λ j * (τ : ℂ))) (-Λ j) s := by
          have h1 : HasDerivAt (fun τ : ℝ => Λ j * (τ : ℂ)) (Λ j) s := by
            simpa using hid.const_mul (Λ j)
          exact h1.fun_neg
        exact ha.cexp
      have hprod := hexp.mul (hdiff_u s)
      have hzero : Complex.exp (-(Λ j * (s : ℂ))) * (-Λ j) * u n s j +
          Complex.exp (-(Λ j * (s : ℂ))) * (Λ j * u n s j) = 0 := by ring
      rw [hzero] at hprod
      exact hprod
    have hconst : Complex.exp (-(Λ j * (t : ℂ))) * u n t j =
        Complex.exp (-(Λ j * ((0 : ℝ) : ℂ))) * u n 0 j :=
      is_const_of_deriv_eq_zero (fun s => (hconst_deriv s).differentiableAt)
        (fun s => (hconst_deriv s).deriv) t 0
    have hu0 : u n 0 j = e n j := by
      simp [u, e, hW0]
    rw [hu0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at hconst
    calc u n t j = Complex.exp (Λ j * (t : ℂ)) * (Complex.exp (-(Λ j * (t : ℂ))) * u n t j) := by
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp (Λ j * (t : ℂ)) * e n j := by rw [hconst]
  -- Step 2: Evaluate e (n + 1) j = whBeta (Λ j / ω) * e n j
  have he_step : ∀ n j, e (n + 1) j = whBeta (Λ j / (ω : ℂ)) * e n j := by
    intro n j
    -- Express W n t = R * u n t + exp(iωt) • wstar
    have hW_eq : ∀ t, W n t = R.mulVec (u n t) +
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • wstar := by
      intro t
      have h1 : R.mulVec (u n t) = W n t - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • wstar := by
        simp only [u, Matrix.mulVec_mulVec, hRRinv, Matrix.one_mulVec]
      rw [h1, sub_add_cancel]
    -- Apply linear functional (R⁻¹.mulVec ·) j to what (n + 1)
    have hcont_W : Continuous (fun t : ℝ => (Real.cos (ω * t) - 1 / 4 : ℝ) • W n t) := by
      have hW_cont : Continuous (W n) := continuous_iff_continuousAt.mpr fun t =>
        (hWderiv n t).continuousAt
      exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
        continuous_const).smul hW_cont
    have hlin : (R⁻¹.mulVec (∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        (Real.cos (ω * t) - 1 / 4 : ℝ) • W n t)) j =
        ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
          (Real.cos (ω * t) - 1 / 4 : ℝ) • (R⁻¹.mulVec (W n t) j) := by
      set L : (Fin m → ℂ) →L[ℝ] ℂ :=
        { toLinearMap :=
            { toFun := fun v => (R⁻¹.mulVec v) j
              map_add' := fun v w => by simp [Matrix.mulVec_add]
              map_smul' := fun c v => by
                simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul,
                  RingHom.id_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring }
          cont := by
            change Continuous (fun v : Fin m → ℂ => ∑ k : Fin m, R⁻¹ j k * v k)
            fun_prop }
      have hcomm := L.intervalIntegral_comp_comm
        (hcont_W.intervalIntegrable (μ := volume) 0 (2 * Real.pi / ω))
      simpa [L] using hcomm.symm
    have hstep1 : (R⁻¹.mulVec (what (n + 1))) j =
        ((2 : ℝ) / (2 * Real.pi / ω) : ℝ) •
          ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
            (Real.cos (ω * t) - 1 / 4 : ℝ) • (R⁻¹.mulVec (W n t) j) := by
      rw [hwhat n, ← hlin]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hinner : ∀ t : ℝ, (R⁻¹.mulVec (W n t)) j =
        Complex.exp (Λ j * (t : ℂ)) * e n j +
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (R⁻¹.mulVec wstar) j := by
      intro t
      rw [hW_eq t, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec, hRinvR,
        Matrix.one_mulVec, hu_sol n t j, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hint1 : IntervalIntegrable
        (fun t : ℝ => (Real.cos (ω * t) - 1 / 4 : ℝ) • (Complex.exp (Λ j * (t : ℂ)) * e n j))
        volume 0 (2 * Real.pi / ω) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint2 : IntervalIntegrable
        (fun t : ℝ => (Real.cos (ω * t) - 1 / 4 : ℝ) •
          (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (R⁻¹.mulVec wstar) j))
        volume 0 (2 * Real.pi / ω) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hsplit : (∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        (Real.cos (ω * t) - 1 / 4 : ℝ) • (R⁻¹.mulVec (W n t) j)) =
        (∫ t in (0 : ℝ)..(2 * Real.pi / ω),
          (Real.cos (ω * t) - 1 / 4 : ℝ) • Complex.exp (Λ j * (t : ℂ))) * e n j +
        (∫ t in (0 : ℝ)..(2 * Real.pi / ω),
          (Real.cos (ω * t) - 1 / 4 : ℝ) • Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) *
          (R⁻¹.mulVec wstar) j := by
      have hcongr : (∫ t in (0 : ℝ)..(2 * Real.pi / ω),
          (Real.cos (ω * t) - 1 / 4 : ℝ) • (R⁻¹.mulVec (W n t) j)) =
          ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
            ((Real.cos (ω * t) - 1 / 4 : ℝ) • (Complex.exp (Λ j * (t : ℂ)) * e n j) +
             (Real.cos (ω * t) - 1 / 4 : ℝ) •
               (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (R⁻¹.mulVec wstar) j)) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hinner t, smul_add]
      rw [hcongr, intervalIntegral.integral_add hint1 hint2]
      congr 1
      · have : (fun t : ℝ => (Real.cos (ω * t) - 1 / 4 : ℝ) • (Complex.exp (Λ j * (t : ℂ)) * e n j)) =
            (fun t : ℝ => ((Real.cos (ω * t) - 1 / 4 : ℝ) • Complex.exp (Λ j * (t : ℂ))) * e n j) := by
          ext t; simp [Complex.real_smul, mul_assoc]
        rw [this, intervalIntegral.integral_mul_const]
      · have : (fun t : ℝ => (Real.cos (ω * t) - 1 / 4 : ℝ) •
              (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (R⁻¹.mulVec wstar) j)) =
            (fun t : ℝ => ((Real.cos (ω * t) - 1 / 4 : ℝ) •
              Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) * (R⁻¹.mulVec wstar) j) := by
          ext t; simp [Complex.real_smul, mul_assoc]
        rw [this, intervalIntegral.integral_mul_const]
    have hwhat_j : (R⁻¹.mulVec (what (n + 1))) j =
        whBeta (Λ j / (ω : ℂ)) * e n j + (R⁻¹.mulVec wstar) j := by
      rw [hstep1, hsplit, smul_add]
      have ha : ((2 : ℝ) / (2 * Real.pi / ω) : ℝ) •
          ((∫ t in (0 : ℝ)..(2 * Real.pi / ω),
            (Real.cos (ω * t) - 1 / 4 : ℝ) • Complex.exp (Λ j * (t : ℂ))) * e n j) =
          whBeta (Λ j / (ω : ℂ)) * e n j := by
        rw [← smul_mul_assoc, integral_exp_scaled ω hω (Λ j)]
      have hb : ((2 : ℝ) / (2 * Real.pi / ω) : ℝ) •
          ((∫ t in (0 : ℝ)..(2 * Real.pi / ω),
            (Real.cos (ω * t) - 1 / 4 : ℝ) • Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) *
            (R⁻¹.mulVec wstar) j) = (R⁻¹.mulVec wstar) j := by
        rw [← smul_mul_assoc, integral_exp_scaled ω hω (Complex.I * (ω : ℂ))]
        have hdiv : Complex.I * (ω : ℂ) / (ω : ℂ) = Complex.I :=
          mul_div_cancel_right₀ Complex.I (Complex.ofReal_ne_zero.mpr hω.ne')
        rw [hdiv, whBeta_I, one_mul]
      rw [ha, hb]
    simp only [e, Matrix.mulVec_sub, Pi.sub_apply, hwhat_j, add_sub_cancel_right]
  -- Step 3: Define r and prove all inequalities
  set E : ℝ := ⨅ j : Fin m,
    min (OMA.S_arxiv_2407_06929.pd (Λ j / (ω : ℂ)) Complex.I)
        (OMA.S_arxiv_2407_06929.pd (Λ j / (ω : ℂ)) (-Complex.I))
  set r : ℝ := if 0 < m then max (1 - E) (1 - δ) else 1 - δ
  have hr_pos : 0 < r := by
    by_cases hm : 0 < m
    · simp only [r, if_pos hm]; exact lt_max_of_lt_right (by linarith)
    · simp only [r, if_neg hm]; linarith
  have hr_lt : r < 1 := by
    by_cases hm : 0 < m
    · simp only [r, if_pos hm]
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hE_pos : 0 < E := by
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ
          (fun j : Fin m => min (OMA.S_arxiv_2407_06929.pd (Λ j / (ω : ℂ)) Complex.I)
            (OMA.S_arxiv_2407_06929.pd (Λ j / (ω : ℂ)) (-Complex.I)))
          Finset.univ_nonempty
        have hE_ge : min (OMA.S_arxiv_2407_06929.pd (Λ j₀ / (ω : ℂ)) Complex.I)
            (OMA.S_arxiv_2407_06929.pd (Λ j₀ / (ω : ℂ)) (-Complex.I)) ≤ E :=
          le_ciInf fun j => hj₀ j (Finset.mem_univ j)
        have hpd_pos : ∀ c : ℂ, Λ j₀ / (ω : ℂ) ≠ c → 0 < OMA.S_arxiv_2407_06929.pd (Λ j₀ / (ω : ℂ)) c := by
          intro c hne_c
          unfold OMA.S_arxiv_2407_06929.pd
          have halpha : 0 < (2 * Real.pi ^ 2 - 3) / (12 * Real.pi) :=
            div_pos (by nlinarith [Real.pi_gt_three]) (by positivity)
          have hdiff : Λ j₀ / (ω : ℂ) - c ≠ 0 := sub_ne_zero.mpr hne_c
          by_cases hre0 : (Λ j₀ / (ω : ℂ) - c).re = 0
          · have him0 : (Λ j₀ / (ω : ℂ) - c).im ≠ 0 := by
              intro h; apply hdiff; exact Complex.ext hre0 h
            have : 0 < |(Λ j₀ / (ω : ℂ) - c).im| ^ 2 := sq_pos_of_pos (abs_pos.mpr him0)
            nlinarith [abs_nonneg (Λ j₀ / (ω : ℂ) - c).re]
          · have : 0 < |(Λ j₀ / (ω : ℂ) - c).re| := abs_pos.mpr hre0
            nlinarith [sq_nonneg |(Λ j₀ / (ω : ℂ) - c).im|]
        have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
        have hmin_pos : 0 < min (OMA.S_arxiv_2407_06929.pd (Λ j₀ / (ω : ℂ)) Complex.I)
            (OMA.S_arxiv_2407_06929.pd (Λ j₀ / (ω : ℂ)) (-Complex.I)) := by
          refine lt_min (hpd_pos _ ?_) (hpd_pos _ ?_)
          · intro h; apply (hΛne j₀).1; rw [div_eq_iff hωc] at h; exact h
          · intro h; apply (hΛne j₀).2; rw [div_eq_iff hωc] at h; rw [h]; ring
        exact lt_of_lt_of_le hmin_pos hE_ge
      exact max_lt (by linarith) (by linarith)
    · simp only [r, if_neg hm]; linarith
  have hr_le : r ≤ max (1 - E) (1 - δ) := by
    by_cases hm : 0 < m
    · simp only [r, if_pos hm, le_refl]
    · simp only [r, if_neg hm]; exact le_max_right _ _
  have hβ_le_r : ∀ j : Fin m, ‖whBeta (Λ j / (ω : ℂ))‖ ≤ r := by
    intro j
    have hm : 0 < m := Fin.pos j
    simp only [r, if_pos hm]
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have hre_div : (Λ j / (ω : ℂ)).re ≤ 0 := by
      rw [Complex.div_ofReal_re]
      exact div_nonpos_of_nonpos_of_nonneg (hΛre j) hω.le
    have hne1 : Λ j / (ω : ℂ) ≠ Complex.I := by
      intro h; apply (hΛne j).1; rw [div_eq_iff hωc] at h; exact h
    have hne2 : Λ j / (ω : ℂ) ≠ -Complex.I := by
      intro h; apply (hΛne j).2; rw [div_eq_iff hωc] at h; rw [h]; ring
    have hb := hβ_bound (Λ j / (ω : ℂ)) hre_div hne1 hne2
    have hE_le : E ≤ min (OMA.S_arxiv_2407_06929.pd (Λ j / (ω : ℂ)) Complex.I)
        (OMA.S_arxiv_2407_06929.pd (Λ j / (ω : ℂ)) (-Complex.I)) :=
      ciInf_le (Set.finite_range _).bddBelow j
    exact hb.trans (max_le_max (by linarith) le_rfl)
  -- Step 4: Prove (19) and (20) for all p ≥ 1
  have h19 : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ),
      ‖WithLp.toLp p (R⁻¹.mulVec (what (n + 1) - wstar))‖ ≤
        r * ‖WithLp.toLp p (R⁻¹.mulVec (what n - wstar))‖ := by
    intro p _ n
    have hfun : R⁻¹.mulVec (what (n + 1) - wstar) =
        fun j => whBeta (Λ j / (ω : ℂ)) * e n j := funext (he_step n)
    rw [hfun]
    exact withLp_norm_mono_mul p hr_pos.le _ _ hβ_le_r
  have h19_iter : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ),
      ‖WithLp.toLp p (R⁻¹.mulVec (what n - wstar))‖ ≤
        r ^ n * ‖WithLp.toLp p (R⁻¹.mulVec (what 0 - wstar))‖ := by
    intro p _ n
    induction n with
    | zero => simp
    | succ k ih =>
      calc ‖WithLp.toLp p (R⁻¹.mulVec (what (k + 1) - wstar))‖
          ≤ r * ‖WithLp.toLp p (R⁻¹.mulVec (what k - wstar))‖ := h19 p k
        _ ≤ r * (r ^ k * ‖WithLp.toLp p (R⁻¹.mulVec (what 0 - wstar))‖) :=
            mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = r ^ (k + 1) * ‖WithLp.toLp p (R⁻¹.mulVec (what 0 - wstar))‖ := by
            rw [pow_succ']; ring
  have h20 : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ),
      ‖WithLp.toLp p (what n - wstar)‖ ≤
        OMA.S_arxiv_2407_06929.opNorm p R * OMA.S_arxiv_2407_06929.opNorm p R⁻¹ *
          r ^ n * ‖WithLp.toLp p (what 0 - wstar)‖ := by
    intro p _ n
    have hrec : what n - wstar = R.mulVec (R⁻¹.mulVec (what n - wstar)) := by
      rw [Matrix.mulVec_mulVec, hRRinv, Matrix.one_mulVec]
    have hopR : 0 ≤ OMA.S_arxiv_2407_06929.opNorm p R := norm_nonneg _
    have h1 := opNorm_mulVec_le p R (R⁻¹.mulVec (what n - wstar))
    rw [← hrec] at h1
    have h2 := h19_iter p n
    have h3 := opNorm_mulVec_le p R⁻¹ (what 0 - wstar)
    calc ‖WithLp.toLp p (what n - wstar)‖
        ≤ OMA.S_arxiv_2407_06929.opNorm p R *
            ‖WithLp.toLp p (R⁻¹.mulVec (what n - wstar))‖ := h1
      _ ≤ OMA.S_arxiv_2407_06929.opNorm p R *
            (r ^ n * ‖WithLp.toLp p (R⁻¹.mulVec (what 0 - wstar))‖) :=
            mul_le_mul_of_nonneg_left h2 hopR
      _ ≤ OMA.S_arxiv_2407_06929.opNorm p R *
            (r ^ n * (OMA.S_arxiv_2407_06929.opNorm p R⁻¹ * ‖WithLp.toLp p (what 0 - wstar)‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (pow_nonneg hr_pos.le n)) hopR
      _ = OMA.S_arxiv_2407_06929.opNorm p R * OMA.S_arxiv_2407_06929.opNorm p R⁻¹ *
            r ^ n * ‖WithLp.toLp p (what 0 - wstar)‖ := by ring
  -- Step 5: Deduce Tendsto what atTop (nhds wstar) from (20) at p = ⊤
  have htend : Filter.Tendsto what Filter.atTop (nhds wstar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
    have hbound_top : ∀ n, ‖what n - wstar‖ ≤
        (OMA.S_arxiv_2407_06929.opNorm ⊤ R * OMA.S_arxiv_2407_06929.opNorm ⊤ R⁻¹ *
          ‖WithLp.toLp ⊤ (what 0 - wstar)‖) * r ^ n := by
      intro n
      have htop_le : ‖what n - wstar‖ ≤ ‖WithLp.toLp ⊤ (what n - wstar)‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _), PiLp.norm_eq_ciSup]
        intro j
        exact le_ciSup (f := fun i : Fin m => ‖(what n - wstar) i‖) (Set.finite_range _).bddAbove j
      linarith [htop_le, h20 ⊤ n]
    refine squeeze_zero (fun n => norm_nonneg _) hbound_top ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul
      (OMA.S_arxiv_2407_06929.opNorm ⊤ R * OMA.S_arxiv_2407_06929.opNorm ⊤ R⁻¹ *
        ‖WithLp.toLp ⊤ (what 0 - wstar)‖)
  exact ⟨r, hr_pos, hr_lt, hr_le, htend, fun p _ => ⟨h19 p, h20 p⟩⟩
