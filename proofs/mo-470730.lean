import OMAStatements.S_mo_470730
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal
open OMA.S_mo_470730

namespace DriftHitting

/-- An integrating factor prevents a continuous difference from having a positive excursion
when its derivative on the positive region is at most proportional to the difference. -/
private theorem comparison_from_derivative
    (D dD : ℝ → ℝ) (K T : ℝ) (hD : Continuous D) (h0 : D 0 ≤ 0)
    (hd : ∀ s ∈ Ioo 0 T, 0 < D s →
      HasDerivAt D (dD s) s ∧ dD s ≤ K * D s) :
    ∀ t ∈ Icc 0 T, D t ≤ 0 := by
  intro t ht
  by_contra! hpos
  let S := Icc 0 t ∩ D ⁻¹' Iic 0
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hD)
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, h0⟩
  obtain ⟨s, hs, hsmax⟩ := hS.exists_isGreatest ⟨0, hS0⟩
  have hst : s < t := lt_of_le_of_ne hs.1.2 (by
    rintro rfl
    exact (not_le_of_gt hpos) hs.2)
  let F : ℝ → ℝ := fun x ↦ D x * Real.exp (-K * x)
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  have hFderiv (x : ℝ) (hx : x ∈ Ioo s t) :
      HasDerivAt F ((dD x - K * D x) * Real.exp (-K * x)) x ∧
        (dD x - K * D x) * Real.exp (-K * x) ≤ 0 := by
    have hxpos : 0 < D x := by
      by_contra! h
      have hxS : x ∈ S := ⟨⟨hs.1.1.trans hx.1.le, hx.2.le⟩, h⟩
      exact (not_le_of_gt hx.1) (hsmax hxS)
    obtain ⟨hdx, hineq⟩ := hd x ⟨hs.1.1.trans_lt hx.1, hx.2.trans_le ht.2⟩ hxpos
    have hExp : HasDerivAt (fun z ↦ Real.exp (-K * z))
        (Real.exp (-K * x) * -K) x := by
      have hLin : HasDerivAt (fun z ↦ -K * z) (-K) x := by
        simpa using (hasDerivAt_id x).const_mul (-K)
      exact hLin.exp
    refine ⟨?_, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hineq) (Real.exp_pos _).le⟩
    have hScalar : (dD x - K * D x) * Real.exp (-K * x) =
        dD x * Real.exp (-K * x) + D x * (Real.exp (-K * x) * -K) := by ring
    rw [hScalar]
    exact hdx.mul hExp
  have hAnti : AntitoneOn F (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t) hFcont.continuousOn
    · rw [interior_Icc]
      exact fun x hx ↦ (hFderiv x hx).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hFderiv x hx).1.deriv]
      exact (hFderiv x hx).2
  have hle : F t ≤ F s := hAnti ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le
  have hsnonpos : F s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.2 (Real.exp_pos _).le
  exact (not_lt_of_ge (hle.trans hsnonpos)) (mul_pos hpos (Real.exp_pos _))

/-- Scalar additive-noise integral equations with ordered drifts and initial conditions are
ordered pathwise when the lower drift is uniformly Lipschitz in the state. -/
private theorem comparison_of_integral_equations
    (a b : ℝ → ℝ → ℝ) (X Y W : ℝ → ℝ) (L T : ℝ)
    (hX : Continuous fun s ↦ a s (X s)) (hY : Continuous fun s ↦ b s (Y s))
    (hLower : ∀ s ∈ Icc 0 T, ∀ x, b s x ≤ a s x)
    (hLip : ∀ s ∈ Icc 0 T, ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (h0 : Y 0 ≤ X 0)
    (hEqX : ∀ t ∈ Icc 0 T, X t = X 0 + W t + ∫ s in 0..t, a s (X s))
    (hEqY : ∀ t ∈ Icc 0 T, Y t = Y 0 + W t + ∫ s in 0..t, b s (Y s)) :
    ∀ t ∈ Icc 0 T, Y t ≤ X t := by
  let f : ℝ → ℝ := fun s ↦ b s (Y s) - a s (X s)
  have hf : Continuous f := hY.sub hX
  let D : ℝ → ℝ := fun t ↦ Y 0 - X 0 + ∫ s in 0..t, f s
  have hDderiv (t : ℝ) : HasDerivAt D (f t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    simpa [D] using h.const_add (Y 0 - X 0)
  have hDcont : Continuous D := continuous_iff_continuousAt.mpr fun t ↦
    (hDderiv t).continuousAt
  have hD0 : D 0 ≤ 0 := by simpa [D] using sub_nonpos.mpr h0
  have hID (t : ℝ) (ht : t ∈ Icc 0 T) : D t = Y t - X t := by
    dsimp [D, f]
    rw [intervalIntegral.integral_sub (hY.intervalIntegrable ..)
      (hX.intervalIntegrable ..), hEqX t ht, hEqY t ht]
    ring
  have hDle := comparison_from_derivative D f L T hDcont hD0 (by
    intro s hs hspos
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    have hsD := hID s hs'
    have hAbs : |Y s - X s| = D s := by
      rw [← hsD, abs_of_pos hspos]
    refine ⟨hDderiv s, ?_⟩
    calc
      f s ≤ b s (Y s) - b s (X s) := sub_le_sub_left (hLower s hs' (X s)) _
      _ ≤ |b s (Y s) - b s (X s)| := le_abs_self _
      _ ≤ L * |Y s - X s| := hLip s hs' (X s) (Y s)
      _ = L * D s := by rw [hAbs])
  intro t ht
  exact sub_nonpos.mp ((hID t ht) ▸ hDle t ht)

/-- The likelihood of a standard Gaussian endpoint after a shift by `-u`. -/
private noncomputable def gaussianTilt (u z : ℝ) : ℝ := Real.exp (-u * z - u ^ 2 / 2)


private theorem gaussian_pdf_mul_tilt (u z : ℝ) :
    gaussianPDFReal 0 1 z * gaussianTilt u z = gaussianPDFReal (-u) 1 z := by
  unfold gaussianPDFReal gaussianTilt
  rw [mul_assoc, ← Real.exp_add]
  push_cast
  congr 2
  ring

private theorem gaussianTilt_measurable (u : ℝ) : Measurable (gaussianTilt u) := by
  unfold gaussianTilt
  fun_prop

/-- Pushing the centered endpoint through a shift by `-u` gives the same Gaussian law
as integrating its likelihood. -/
private theorem gaussian_integral_tilt (u : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    ∫ z in A, gaussianTilt u z ∂(gaussianReal 0 1) = (gaussianReal (-u) 1).real A := by
  rw [← integral_indicator hA, integral_gaussianReal_eq_integral_smul (by norm_num),
    Measure.real, gaussianReal_apply_eq_integral (-u) (by norm_num)]
  rw [ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg (-u) 1)),
    ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ A
  · simpa [indicator_of_mem hz, smul_eq_mul] using gaussian_pdf_mul_tilt u z
  · simp [indicator_of_notMem hz]

private theorem normalShiftGap_upper (u : ℝ) (hu : 0 ≤ u) :
    normalShiftGap u ≤ u / Real.sqrt (2 * Real.pi) := by
  unfold normalShiftGap
  let K := (Real.sqrt (2 * Real.pi))⁻¹
  have hmass : volume (Ico (-u / 2) (u / 2)) ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hK : IntegrableOn (fun _ : ℝ ↦ K) (Ico (-u / 2) (u / 2)) volume :=
    integrableOn_const hmass
  calc
    _ ≤ ∫ _ in Ico (-u / 2) (u / 2), K := by
      apply integral_mono (integrable_gaussianPDFReal 0 1).integrableOn hK
      intro z
      have hExp : Real.exp (-(z ^ 2) / 2) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg z])
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      exact mul_le_of_le_one_right (by positivity) hExp
    _ = _ := by
      rw [setIntegral_const, Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (by linarith)]
      change (u / 2 - -u / 2) * K = u / Real.sqrt (2 * Real.pi)
      rw [div_eq_mul_inv u]
      congr 1
      ring

section Endpoint

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem gaussianTilt_integrable (Z : Ω → ℝ) (hZ : Measurable Z)
    (hLaw : Measure.map Z μ = gaussianReal 0 1) (u : ℝ) :
    Integrable (fun w ↦ gaussianTilt u (Z w)) μ := by
  refine Integrable.of_integral_ne_zero ?_
  rw [← integral_map_of_stronglyMeasurable hZ (gaussianTilt_measurable u).stronglyMeasurable,
    hLaw, ← setIntegral_univ, gaussian_integral_tilt u univ MeasurableSet.univ]
  simp

/-- The exact one-sided total variation bound from an exponential Gaussian likelihood.
The maximizing event is the half-space on which the likelihood is at least one. -/
private theorem gaussian_event_tilt_le (Z : Ω → ℝ) (hZ : Measurable Z)
    (hLaw : Measure.map Z μ = gaussianReal 0 1) (u : ℝ) (hu : 0 ≤ u)
    (A : Set Ω) (hA : MeasurableSet A) :
    (∫ w in A, gaussianTilt u (Z w) ∂μ) - μ.real A ≤ normalShiftGap u := by
  have hI := gaussianTilt_integrable μ Z hZ hLaw u
  let Q : Set Ω := Z ⁻¹' Iio (-u / 2)
  have hQ : MeasurableSet Q := hZ measurableSet_Iio
  let F : Ω → ℝ := fun w ↦ gaussianTilt u (Z w) - 1
  have hF : Integrable F μ := hI.sub (integrable_const 1)
  have hMax : (∫ w in A, F w ∂μ) ≤ ∫ w in Q, F w ∂μ := by
    rw [← integral_indicator hA, ← integral_indicator hQ]
    apply integral_mono (hF.indicator hA) (hF.indicator hQ)
    intro w
    have hPos (hw : w ∈ Q) : 0 ≤ F w := by
      change Z w < -u / 2 at hw
      have he : 0 ≤ -u * Z w - u ^ 2 / 2 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hw.le)]
      exact sub_nonneg.mpr (by simpa [gaussianTilt] using Real.exp_le_exp.mpr he)
    have hNeg (hw : w ∉ Q) : F w ≤ 0 := by
      change ¬Z w < -u / 2 at hw
      have he : -u * Z w - u ^ 2 / 2 ≤ 0 := by
        nlinarith [mul_nonneg hu (sub_nonneg.mpr (le_of_not_gt hw))]
      exact sub_nonpos.mpr (by simpa [gaussianTilt] using Real.exp_le_exp.mpr he)
    by_cases hwa : w ∈ A <;> by_cases hwq : w ∈ Q
    · rw [indicator_of_mem hwa, indicator_of_mem hwq]
    · simpa [indicator_of_mem hwa, indicator_of_notMem hwq] using hNeg hwq
    · simpa [indicator_of_notMem hwa, indicator_of_mem hwq] using hPos hwq
    · rw [indicator_of_notMem hwa, indicator_of_notMem hwq]
  have hCut : (∫ w in Q, F w ∂μ) = normalShiftGap u := by
    change (∫ w in Z ⁻¹' Iio (-u / 2), gaussianTilt u (Z w) - 1 ∂μ) = _
    rw [← setIntegral_map (f := fun z ↦ gaussianTilt u z - 1) measurableSet_Iio
      ((gaussianTilt_measurable u).sub measurable_const).stronglyMeasurable.aestronglyMeasurable
      hZ.aemeasurable, hLaw]
    have hCentered : Integrable (gaussianTilt u) (gaussianReal 0 1) :=
      gaussianTilt_integrable (gaussianReal 0 1) id measurable_id Measure.map_id u
    rw [integral_sub hCentered.integrableOn (integrable_const 1).integrableOn,
      gaussian_integral_tilt u _ measurableSet_Iio, setIntegral_const]
    simp only [smul_eq_mul, mul_one]
    have hShift : (gaussianReal (-u) 1).real (Iio (-u / 2)) =
        (gaussianReal 0 1).real (Iio (u / 2)) := by
      have hM : (gaussianReal 0 1).map (fun z ↦ z + -u) = gaussianReal (-u) 1 := by
        simpa using gaussianReal_map_add_const (μ := 0) (v := 1) (-u)
      have hPre : (fun z : ℝ ↦ z + -u) ⁻¹' Iio (-u / 2) = Iio (u / 2) := by
        ext z
        change z + -u < -u / 2 ↔ z < u / 2
        constructor <;> intro h <;> linarith
      rw [← hM, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Iio, hPre]
      rfl
    have hDiff : Iio (u / 2) \ Iio (-u / 2) = Ico (-u / 2) (u / 2) := by
      ext z
      change (z < u / 2 ∧ ¬ z < -u / 2) ↔ -u / 2 ≤ z ∧ z < u / 2
      rw [not_lt, and_comm]
    have hSub : Iio (-u / 2) ⊆ Iio (u / 2) := Iio_subset_Iio (by linarith)
    rw [hShift, ← measureReal_sdiff hSub measurableSet_Iio, hDiff, Measure.real,
      gaussianReal_apply_eq_integral 0 (by norm_num),
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]
    rfl
  calc
    _ = ∫ w in A, F w ∂μ := by
      dsimp [F]
      rw [integral_sub hI.integrableOn (integrable_const 1).integrableOn, setIntegral_const]
      simp
    _ ≤ _ := hMax.trans_eq hCut

end Endpoint

private theorem gaussianReal_with_tilt (u : ℝ) :
    (gaussianReal 0 1).withDensity (fun z ↦ ENNReal.ofReal (gaussianTilt u z)) =
      gaussianReal (-u) 1 := by
  have hTilt : Measurable (fun z ↦ ENNReal.ofReal (gaussianTilt u z)) :=
    ENNReal.measurable_ofReal.comp (gaussianTilt_measurable u)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    gaussianReal_of_var_ne_zero (-u) one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) hTilt]
  congr 1
  ext z
  simp only [gaussianPDF, Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z),
    gaussian_pdf_mul_tilt]

private theorem bridge_shift_event {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (u : ℝ) (A : Set (E × ℝ)) (hA : MeasurableSet A) :
    (ν.prod (gaussianReal 0 1)).real ((fun p : E × ℝ ↦ (p.1, p.2 - u)) ⁻¹' A) =
      ∫ p in A, gaussianTilt u p.2 ∂(ν.prod (gaussianReal 0 1)) := by
  have hMap : (ν.prod (gaussianReal 0 1)).map (fun p : E × ℝ ↦ (p.1, p.2 - u)) =
      ν.prod (gaussianReal (-u) 1) := by
    have h := Measure.map_prod_map ν (gaussianReal 0 1) measurable_id
      (show Measurable fun z : ℝ ↦ z - u by fun_prop)
    rw [Measure.map_id, gaussianReal_map_sub_const, zero_sub] at h
    exact h.symm
  have hTilt : Measurable (fun z ↦ ENNReal.ofReal (gaussianTilt u z)) :=
    ENNReal.measurable_ofReal.comp (gaussianTilt_measurable u)
  rw [← map_measureReal_apply (show Measurable (fun p : E × ℝ ↦ (p.1, p.2 - u)) by
      fun_prop) hA, hMap, ← gaussianReal_with_tilt u,
      prod_withDensity_right hTilt]
  rw [Measure.real, withDensity_apply _ hA]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun p : E × ℝ ↦ (Real.exp_pos (-u * p.2 - u ^ 2 / 2)).le)
    ((gaussianTilt_measurable u).comp measurable_snd).stronglyMeasurable.aestronglyMeasurable).symm

/-- The Brownian bridge component does not change under linear path shifts. For any
measurable event of the bridge and a standard normal endpoint independent of it,
shifting the endpoint translates the event by the Gaussian likelihood. -/
private theorem independent_bridge_event {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → E) (Z : Ω → ℝ)
    (hB : Measurable B) (hZ : Measurable Z)
    (hLaw : Measure.map Z μ = gaussianReal 0 1)
    (hIndep : IndepFun B Z μ) (u : ℝ)
    (A : Set (E × ℝ)) (hA : MeasurableSet A) :
    μ.real ((fun w ↦ (B w, Z w - u)) ⁻¹' A) =
      ∫ w in (fun w ↦ (B w, Z w)) ⁻¹' A, gaussianTilt u (Z w) ∂μ := by
  let F : Ω → E × ℝ := fun w ↦ (B w, Z w)
  let D : E × ℝ → E × ℝ := fun p ↦ (p.1, p.2 - u)
  have hF : Measurable F := hB.prodMk hZ
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hMap : Measure.map F μ = (Measure.map B μ).prod (gaussianReal 0 1) := by
    rw [← hLaw]
    exact hIndep.map_prod_eq_prod_map_map hB.aemeasurable hZ.aemeasurable
  have hProb : IsProbabilityMeasure (Measure.map B μ) := Measure.isProbabilityMeasure_map hB.aemeasurable
  change μ.real (F ⁻¹' (D ⁻¹' A)) = _
  rw [← map_measureReal_apply hF (hD hA), hMap,
    @bridge_shift_event E _ (Measure.map B μ) hProb u A hA, ← hMap]
  exact setIntegral_map (f := fun p ↦ gaussianTilt u p.2) hA
    ((gaussianTilt_measurable u).comp measurable_snd).stronglyMeasurable.aestronglyMeasurable
    hF.aemeasurable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Brownian motion with its affine terminal interpolation removed. -/
private noncomputable def brownianBridge (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) (s : Iic t) : ℝ :=
  W s w - ((s : ℝ≥0) : ℝ) / (t : ℝ) * W t w

/-- Terminal Brownian evaluation standardized to have variance one. -/
private noncomputable def brownianEndpoint (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  W t w / Real.sqrt (t : ℝ)

/-- Affine interpolation reconstructs the path from the bridge and its endpoint. -/
private noncomputable def pathFromBridge (t : ℝ≥0) (p : (Iic t → ℝ) × ℝ) (s : Iic t) : ℝ :=
  p.1 s + ((s : ℝ≥0) : ℝ) / (t : ℝ) * (Real.sqrt (t : ℝ) * p.2)

private theorem brownianBridge_measurable (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (hW : ∀ s, Measurable (W s)) : Measurable (brownianBridge W t) := by
  unfold brownianBridge
  exact measurable_pi_lambda _ fun s ↦ (hW s).sub (measurable_const.mul (hW t))

private theorem brownianEndpoint_measurable (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (hW : ∀ s, Measurable (W s)) : Measurable (brownianEndpoint W t) :=
  (hW t).div_const _

private theorem pathFromBridge_measurable (t : ℝ≥0) : Measurable (pathFromBridge t) := by
  unfold pathFromBridge
  exact measurable_pi_lambda _ fun s ↦ ((measurable_pi_apply s).comp measurable_fst).add
    (measurable_const.mul (measurable_const.mul measurable_snd))

private theorem brownianEndpoint_normal {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
    (hW : IsPreBrownianReal W μ) (hMeas : ∀ s, Measurable (W s))
    (t : ℝ≥0) (ht : 0 < t) :
    Measure.map (brownianEndpoint W t) μ = gaussianReal 0 1 := by
  have hComp : brownianEndpoint W t = (fun z : ℝ ↦ z / Real.sqrt (t : ℝ)) ∘ W t := rfl
  rw [hComp, ← Measure.map_map (by fun_prop) (hMeas t),
    (hW.hasLaw_eval t).map_eq, gaussianReal_map_div_const, zero_div]
  congr 1
  have hSquare : NNReal.mk (Real.sqrt (t : ℝ) ^ 2) (sq_nonneg _) = t := by
    exact NNReal.coe_injective (Real.sq_sqrt t.coe_nonneg)
  rw [hSquare, div_self ht.ne']

/-- The bridge and the endpoint are jointly Gaussian and have zero cross covariance. -/
private theorem brownian_bridge_independent {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
    (hW : IsPreBrownianReal W μ) (t : ℝ≥0) (ht : 0 < t) :
    IndepFun (brownianBridge W t) (brownianEndpoint W t) μ := by
  classical
  let U : Iic t → Ω → ℝ := fun s w ↦ brownianBridge W t w s
  let V : Unit → Ω → ℝ := fun _ w ↦ W t w
  have hGauss : IsGaussianProcess (Sum.elim U V) μ := by
    apply hW.isGaussianProcess.of_isGaussianProcess
    rintro (s | _)
    · refine ⟨{s.1, t}, ?_, ?_⟩
      · exact
          { toFun x := x ⟨s.1, by simp⟩ - ((s : ℝ≥0) : ℝ) / (t : ℝ) * x ⟨t, by simp⟩
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring }
      · intro w
        rfl
    · refine ⟨{t}, ?_, ?_⟩
      · exact
          { toFun x := x ⟨t, by simp⟩
            map_add' x y := by simp
            map_smul' c x := by simp }
      · intro w
        rfl
  have hCov (s : Iic t) (i : Unit) : cov[U s, V i; μ] = 0 := by
    have := hW.isGaussianProcess.isProbabilityMeasure
    have hT : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    change cov[fun w ↦ W s w - ((s : ℝ≥0) : ℝ) / (t : ℝ) * W t w, W t; μ] = 0
    rw [covariance_fun_sub_left, covariance_const_mul_left, hW.covariance_eval,
      hW.covariance_eval]
    · have hst : (s : ℝ≥0) ≤ t := s.2
      rw [min_eq_left hst, min_self, div_mul_cancel₀ _ hT, sub_self]
    · exact (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    · exact (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.const_mul _
    · exact (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  have hU : ∀ s, AEMeasurable (U s) μ := fun s ↦
    (hW.aemeasurable s).sub ((hW.aemeasurable t).const_mul _)
  have hV : ∀ i, AEMeasurable (V i) μ := fun _ ↦ hW.aemeasurable t
  have hInd := hGauss.indepFun_of_covariance_eq_zero hU hV hCov
  exact hInd.comp measurable_id ((measurable_pi_apply ()).div_const (Real.sqrt (t : ℝ)))

omit [MeasurableSpace Ω] in
private theorem brownian_bridge_reconstruct (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ht : 0 < t)
    (w : Ω) :
    pathFromBridge t (brownianBridge W t w, brownianEndpoint W t w) =
      fun s : Iic t ↦ W s w := by
  ext s
  have hSqrt : Real.sqrt (t : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast ht)).ne'
  simp only [pathFromBridge, brownianBridge, brownianEndpoint]
  rw [mul_div_cancel₀ _ hSqrt, sub_add_cancel]

omit [MeasurableSpace Ω] in
private theorem brownian_bridge_reconstruct_shift (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ht : 0 < t)
    (w : Ω) (ε : ℝ) :
    pathFromBridge t (brownianBridge W t w, brownianEndpoint W t w - ε * Real.sqrt (t : ℝ)) =
      fun s : Iic t ↦ W s w - ε * ((s : ℝ≥0) : ℝ) := by
  ext s
  have hT : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hSqrt : Real.sqrt (t : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast ht)).ne'
  have hShift : Real.sqrt (t : ℝ) * (ε * Real.sqrt (t : ℝ)) = ε * (t : ℝ) := by
    calc
      _ = ε * Real.sqrt (t : ℝ) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt t.coe_nonneg]
  simp only [pathFromBridge, brownianBridge, brownianEndpoint, mul_sub]
  rw [mul_div_cancel₀ _ hSqrt, hShift]
  field_simp
  ring

/-- Deterministic linear translation of the Brownian path, proved from the independence of
its bridge and endpoint. The event is measurable for the coordinate sigma algebra. -/
private theorem brownian_linear_shift {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
    (hW : IsPreBrownianReal W μ) (hMeas : ∀ s, Measurable (W s))
    (t : ℝ≥0) (ht : 0 < t) (ε : ℝ)
    (A : Set (Iic t → ℝ)) (hA : MeasurableSet A) :
    μ.real ((fun w (s : Iic t) ↦ W s w - ε * ((s : ℝ≥0) : ℝ)) ⁻¹' A) =
      ∫ w in (fun w (s : Iic t) ↦ W s w) ⁻¹' A,
        gaussianTilt (ε * Real.sqrt (t : ℝ)) (brownianEndpoint W t w) ∂μ := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have h := independent_bridge_event μ (brownianBridge W t) (brownianEndpoint W t)
    (brownianBridge_measurable W t hMeas) (brownianEndpoint_measurable W t hMeas)
    (brownianEndpoint_normal hW hMeas t ht) (brownian_bridge_independent hW t ht)
    (ε * Real.sqrt (t : ℝ)) ((pathFromBridge t) ⁻¹' A) ((pathFromBridge_measurable t) hA)
  simpa only [← preimage_comp, Function.comp_def, brownian_bridge_reconstruct W t ht,
    brownian_bridge_reconstruct_shift W t ht] using h

private theorem hitsBy_of_pathwise_le {Ω : Type*} {X Y : Ω → ℝ → ℝ} {t : ℝ}
    (h : ∀ w s, s ∈ Icc 0 t → X w s ≤ Y w s) : hitsBy Y t ⊆ hitsBy X t := by
  intro w hw
  obtain ⟨s, hs, hYs⟩ := hw
  exact ⟨s, hs, (h w s hs).trans hYs⟩

/-- A Lipschitz solution driven by the same Brownian motion has a different hit decision
by time `t` only with probability bounded by the Gaussian shift gap. A single cylinder
event of the noise paths represents the hit for the reference drift under the original
and the linearly shifted noises. The usual Lipschitz solution map gives this event. -/
private theorem brownian_drift_hit_stability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (hMeas : ∀ s, Measurable (W s))
    (t : ℝ≥0) (ht : 0 < t) (ε L x₀ : ℝ) (hε : 0 ≤ ε)
    (a b : ℝ → ℝ → ℝ)
    (ha : Continuous fun p : ℝ × ℝ ↦ a p.1 p.2)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (hDiff : ∀ s ∈ Icc 0 (t : ℝ), ∀ x, |a s x - b s x| ≤ ε)
    (hLip : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (X Y U : Ω → ℝ → ℝ)
    (hX : AdditiveSolution a W X t x₀) (hY : AdditiveSolution b W Y t x₀)
    (hU : AdditiveSolution (fun s x ↦ b s x - ε) W U t x₀)
    (A : Set (Iic t → ℝ)) (hA : MeasurableSet A)
    (hHitY : hitsBy Y t = (fun w (s : Iic t) ↦ W s w) ⁻¹' A)
    (hHitU : hitsBy U t = (fun w (s : Iic t) ↦ W s w - ε * ((s : ℝ≥0) : ℝ)) ⁻¹' A) :
    μ.real (hitsBy X t \ hitsBy Y t) ≤ normalShiftGap (ε * Real.sqrt (t : ℝ)) ∧
      normalShiftGap (ε * Real.sqrt (t : ℝ)) ≤
        ε * Real.sqrt (t : ℝ) / Real.sqrt (2 * Real.pi) := by
  have hProb := hW.isGaussianProcess.isProbabilityMeasure
  have hLower (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) (x : ℝ) : b s x - ε ≤ a s x := by
    linarith [(neg_le_of_abs_le (hDiff s hs x))]
  have hLowLip (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) (x y : ℝ) :
      |b s y - ε - (b s x - ε)| ≤ L * |y - x| := by
    convert hLip s hs x y using 1
    ring_nf
  have hLowCont (w : Ω) : Continuous (fun s ↦ b s (U w s) - ε) :=
    (hb.comp (continuous_id.prodMk (hU.continuous_path w))).sub continuous_const
  have hE (w : Ω) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      U w s = U w 0 + W s.toNNReal w + ∫ z in 0..s, b z (U w z) - ε := by
    rw [hU.initial w]
    exact hU.equation w s hs
  have hUX (w : Ω) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) : U w s ≤ X w s := by
    apply comparison_of_integral_equations a (fun r x ↦ b r x - ε)
      (X w) (U w) (fun r ↦ W r.toNNReal w) L t
      (ha.comp (continuous_id.prodMk (hX.continuous_path w))) (hLowCont w)
      hLower hLowLip
    · rw [hU.initial w, hX.initial w]
    · intro r hr
      rw [hX.initial w]
      exact hX.equation w r hr
    · exact hE w
    · exact hs
  have hUY (w : Ω) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) : U w s ≤ Y w s := by
    apply comparison_of_integral_equations b (fun r x ↦ b r x - ε)
      (Y w) (U w) (fun r ↦ W r.toNNReal w) L t
      (hb.comp (continuous_id.prodMk (hY.continuous_path w))) (hLowCont w)
      (fun _ _ _ ↦ sub_le_self _ hε) hLowLip
    · rw [hU.initial w, hY.initial w]
    · intro r hr
      rw [hY.initial w]
      exact hY.equation w r hr
    · exact hE w
    · exact hs
  have hSY : MeasurableSet (hitsBy Y t) := by
    rw [hHitY]
    exact (measurable_pi_lambda (fun w (s : Iic t) ↦ W s w) fun s ↦ hMeas s) hA
  have hTranslation : μ.real (hitsBy U t) =
      ∫ w in hitsBy Y t, gaussianTilt (ε * Real.sqrt (t : ℝ)) (brownianEndpoint W t w) ∂μ := by
    rw [hHitU, hHitY]
    exact brownian_linear_shift hW hMeas t ht ε A hA
  have hu : 0 ≤ ε * Real.sqrt (t : ℝ) := mul_nonneg hε (Real.sqrt_nonneg _)
  refine ⟨?_, normalShiftGap_upper _ hu⟩
  calc
    _ ≤ μ.real (hitsBy U t \ hitsBy Y t) :=
      measureReal_mono (sdiff_subset_sdiff_left (hitsBy_of_pathwise_le hUX))
    _ = μ.real (hitsBy U t) - μ.real (hitsBy Y t) :=
      measureReal_sdiff (hitsBy_of_pathwise_le hUY) hSY
    _ ≤ _ := by
      rw [hTranslation]
      exact gaussian_event_tilt_le μ (brownianEndpoint W t) (brownianEndpoint_measurable W t hMeas)
        (brownianEndpoint_normal hW hMeas t ht) _ hu _ hSY

local instance (K : Type*) [TopologicalSpace K] : MeasurableSpace C(K, ℝ) := borel _
local instance (K : Type*) [TopologicalSpace K] : BorelSpace C(K, ℝ) := ⟨rfl⟩

/-- On a compact metric time domain, every Borel event of continuous paths is the trace
of an event in the coordinate sigma algebra on all functions. -/
private theorem continuous_path_event_has_cylinder_extension
    {K : Type*} [MetricSpace K] [CompactSpace K]
    (B : Set C(K, ℝ)) (hB : MeasurableSet B) :
    ∃ A : Set (K → ℝ), MeasurableSet A ∧
      ∀ f : C(K, ℝ), (⇑f : K → ℝ) ∈ A ↔ f ∈ B := by
  obtain ⟨D, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense K
  have : Countable D := hCount.to_subtype
  let r : C(K, ℝ) → D → ℝ := fun f x ↦ f x
  let q : (K → ℝ) → D → ℝ := fun f x ↦ f x
  have hr : Measurable r := measurable_pi_lambda _ fun x ↦ (continuous_eval_const (x : K)).measurable
  have hq : Measurable q := measurable_pi_lambda _ fun x ↦ measurable_pi_apply (x : K)
  have hInj : Injective r := by
    intro f g h
    ext x
    have hSub : D ⊆ {y : K | f y = g y} := by
      intro y hy
      exact congrFun h ⟨y, hy⟩
    have hClosed : IsClosed {y : K | f y = g y} := isClosed_eq f.continuous g.continuous
    exact (closure_minimal hSub hClosed) (hDense x)
  have hEmb := hr.measurableEmbedding hInj
  refine ⟨q ⁻¹' (r '' B), hq (hEmb.measurableSet_image.mpr hB), ?_⟩
  intro f
  change r f ∈ r '' B ↔ f ∈ B
  exact hInj.mem_set_image

/-- A continuous solution map sends the event of reaching the closed lower threshold
back to a cylinder-measurable event on unbundled noise paths. -/
private theorem continuous_solver_hit_event {K : Type*} [MetricSpace K] [CompactSpace K]
    (S : C(K, ℝ) → C(K, ℝ)) (hS : Continuous S) :
    ∃ A : Set (K → ℝ), MeasurableSet A ∧
      ∀ f : C(K, ℝ), (⇑f : K → ℝ) ∈ A ↔ ∃ s : K, S f s ≤ 0 := by
  let B : Set (C(K, ℝ) × K) := {p | p.1 p.2 ≤ 0}
  have hB : IsClosed B := isClosed_le continuous_eval continuous_const
  have hImage : IsClosed (Prod.fst '' B) := isClosedMap_fst_of_compactSpace B hB
  obtain ⟨A, hA, hRep⟩ := continuous_path_event_has_cylinder_extension (S ⁻¹' (Prod.fst '' B))
    (hImage.preimage hS).measurableSet
  refine ⟨A, hA, fun f ↦ (hRep f).trans ?_⟩
  constructor
  · rintro ⟨⟨_, s⟩, hs, hEq⟩
    exact ⟨s, hEq ▸ hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨⟨S f, s⟩, hs, rfl⟩

/-- Continuous dependence on the driver in the additive Lipschitz equation, obtained
by applying the integrating factor comparison to the integral of the path difference. -/
private theorem additive_solution_bound
    (b : ℝ → ℝ → ℝ) (X Y W V : ℝ → ℝ) (L T x₀ δ : ℝ)
    (hX : Continuous X) (hY : Continuous Y)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Icc 0 T, ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (hNoise : ∀ s ∈ Icc 0 T, |W s - V s| ≤ δ)
    (hEqX : ∀ t ∈ Icc 0 T, X t = x₀ + W t + ∫ s in 0..t, b s (X s))
    (hEqY : ∀ t ∈ Icc 0 T, Y t = x₀ + V t + ∫ s in 0..t, b s (Y s)) :
    ∀ t ∈ Icc 0 T, |X t - Y t| ≤ δ * Real.exp (L * t) := by
  let k : ℝ → ℝ := fun s ↦ L * |X s - Y s|
  have hk : Continuous k := continuous_const.mul (hX.sub hY).abs
  let F : ℝ → ℝ := fun t ↦ δ + ∫ s in 0..t, k s
  have hFderiv (t : ℝ) : HasDerivAt F (k t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
    simpa [F] using h.const_add δ
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hFderiv t).continuousAt
  have hFbound (t : ℝ) (ht : t ∈ Icc 0 T) : |X t - Y t| ≤ F t := by
    let j : ℝ → ℝ := fun s ↦ b s (X s) - b s (Y s)
    have hj : Continuous j := (hb.comp (continuous_id.prodMk hX)).sub
      (hb.comp (continuous_id.prodMk hY))
    have hE : X t - Y t = (W t - V t) + ∫ s in 0..t, j s := by
      dsimp [j]
      rw [hEqX t ht, hEqY t ht, intervalIntegral.integral_sub]
      · ring
      · exact (hb.comp (continuous_id.prodMk hX)).intervalIntegrable _ _
      · exact (hb.comp (continuous_id.prodMk hY)).intervalIntegrable _ _
    rw [hE]
    calc
      _ ≤ |W t - V t| + |∫ s in 0..t, j s| := abs_add_le _ _
      _ ≤ δ + ∫ s in 0..t, |j s| :=
        add_le_add (hNoise t ht) (intervalIntegral.abs_integral_le_integral_abs ht.1)
      _ ≤ F t := by
        apply add_le_add_right
        apply intervalIntegral.integral_mono_on ht.1 (hj.abs.intervalIntegrable _ _)
          (hk.intervalIntegrable _ _)
        intro s hs
        exact hLip s ⟨hs.1, hs.2.trans ht.2⟩ (Y s) (X s)
  let G : ℝ → ℝ := fun t ↦ δ * Real.exp (L * t)
  have hG : Continuous G := by
    dsimp [G]
    fun_prop
  have hGderiv (t : ℝ) : HasDerivAt G (L * G t) t := by
    have hLin : HasDerivAt (fun r : ℝ ↦ L * r) L t := by
      simpa using (hasDerivAt_id t).const_mul L
    have hScalar : L * G t = δ * (Real.exp (L * t) * L) := by dsimp [G]; ring
    rw [hScalar]
    exact hLin.exp.const_mul δ
  have hFG : ∀ t ∈ Icc 0 T, F t - G t ≤ 0 := by
    apply comparison_from_derivative (F - G) (fun t ↦ k t - L * G t) L T (hF.sub hG)
    · change F 0 - G 0 ≤ 0
      simp [F, G]
    · intro s hs _
      refine ⟨(hFderiv s).sub (hGderiv s), ?_⟩
      have h := mul_le_mul_of_nonneg_left (hFbound s ⟨hs.1.le, hs.2.le⟩) hL
      change k s - L * G s ≤ L * (F s - G s)
      dsimp [k]
      linarith
  intro t ht
  exact (hFbound t ht).trans (sub_nonpos.mp (hFG t ht))

/-- Clamped extension of a real time to the compact nonnegative horizon. -/
private noncomputable def horizonTime (t : ℝ≥0) (s : ℝ) : Iic t :=
  ⟨min s.toNNReal t, show min s.toNNReal t ≤ t from min_le_right _ _⟩

private theorem horizonTime_continuous (t : ℝ≥0) : Continuous (horizonTime t) :=
  (continuous_real_toNNReal.min (continuous_const (y := t))).subtype_mk _

private theorem horizonTime_coe_of_mem (t : ℝ≥0) {s : ℝ} (hs : s ∈ Icc 0 (t : ℝ)) :
    (horizonTime t s : ℝ≥0) = s.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)

private theorem horizonTime_of_point (t : ℝ≥0) (s : Iic t) :
    horizonTime t (((s : ℝ≥0) : ℝ)) = s := by
  apply Subtype.ext
  exact (horizonTime_coe_of_mem t ⟨(s : ℝ≥0).coe_nonneg, s.2⟩).trans
    Real.toNNReal_coe

/-- A deterministic solution map for an additive-noise integral equation on a
compact time interval. Its defining equation is required for each continuous driver. -/
private def IsAdditiveSolver (b : ℝ → ℝ → ℝ) (t : ℝ≥0) (x₀ : ℝ)
    (S : C(Iic t, ℝ) → C(Iic t, ℝ)) : Prop :=
  ∀ f s, s ∈ Icc 0 (t : ℝ) →
    S f (horizonTime t s) =
      x₀ + f (horizonTime t s) + ∫ z in 0..s, b z (S f (horizonTime t z))

/-- A deterministic solution map has at most an exponential sensitivity to the driver. -/
private theorem additive_solver_continuous (b : ℝ → ℝ → ℝ) (t : ℝ≥0) (L x₀ : ℝ)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (S : C(Iic t, ℝ) → C(Iic t, ℝ)) (hS : IsAdditiveSolver b t x₀ S) :
    Continuous S := by
  have : CompactSpace (Iic t) := by
    rw [← isCompact_iff_compactSpace, show Iic t = Icc 0 t by ext x; simp]
    exact isCompact_Icc
  apply (LipschitzWith.of_dist_le_mul (f := S) (K := ⟨Real.exp (L * (t : ℝ)), (Real.exp_pos _).le⟩) ?_).continuous
  intro f g
  apply (ContinuousMap.dist_le (mul_nonneg (Real.exp_pos (L * (t : ℝ))).le dist_nonneg)).mpr
  intro s
  have hBound := additive_solution_bound b
    (fun r ↦ S f (horizonTime t r)) (fun r ↦ S g (horizonTime t r))
    (fun r ↦ f (horizonTime t r)) (fun r ↦ g (horizonTime t r)) L t x₀ (dist f g)
    ((S f).continuous.comp (horizonTime_continuous t))
    ((S g).continuous.comp (horizonTime_continuous t)) hb hL hLip
    (fun r _ ↦ (Real.dist_eq _ _).symm ▸ ContinuousMap.dist_apply_le_dist (horizonTime t r))
    (hS f) (hS g) (s : ℝ≥0) ⟨(s : ℝ≥0).coe_nonneg, s.2⟩
  rw [horizonTime_of_point] at hBound
  rw [Real.dist_eq]
  calc
    _ ≤ dist f g * Real.exp (L * (((s : ℝ≥0) : ℝ))) := hBound
    _ ≤ _ := by
      change _ ≤ Real.exp (L * (t : ℝ)) * dist f g
      rw [mul_comm (Real.exp (L * (t : ℝ)))]
      gcongr
      exact s.2

private theorem horizon_compact (t : ℝ≥0) : CompactSpace (Iic t) := by
  rw [← isCompact_iff_compactSpace, show Iic t = Icc 0 t by ext x; simp]
  exact isCompact_Icc

private theorem horizonTime_real_of_mem (t : ℝ≥0) {s : ℝ} (hs : s ∈ Icc 0 (t : ℝ)) :
    (((horizonTime t s : ℝ≥0)) : ℝ) = s := by
  rw [horizonTime_coe_of_mem t hs, Real.coe_toNNReal _ hs.1]

/-- One Picard step on the whole compact path standard space. -/
private noncomputable def picardStep (b : ℝ → ℝ → ℝ)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (t : ℝ≥0) (x₀ : ℝ) (f g : C(Iic t, ℝ)) : C(Iic t, ℝ) where
  toFun s := x₀ + f s + ∫ z in 0..(((s : ℝ≥0) : ℝ)), b z (g (horizonTime t z))
  continuous_toFun := by
    have hInt : Continuous fun z : ℝ ↦ b z (g (horizonTime t z)) :=
      hb.comp (continuous_id.prodMk (g.continuous.comp (horizonTime_continuous t)))
    have hPrimitive : Continuous fun r : ℝ ↦ ∫ z in 0..r, b z (g (horizonTime t z)) := by
      refine continuous_iff_continuousAt.mpr fun r ↦ ?_
      exact (intervalIntegral.integral_hasDerivAt_right (hInt.intervalIntegrable 0 r)
        hInt.stronglyMeasurable.stronglyMeasurableAtFilter hInt.continuousAt).continuousAt
    exact (continuous_const.add f.continuous).add
      (hPrimitive.comp (NNReal.continuous_coe.comp continuous_subtype_val))

/-- The Picard iterate contracts at a factorial rate, uniformly on the given interval. -/
private theorem picard_iteration_bound (b : ℝ → ℝ → ℝ)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (t : ℝ≥0) (x₀ L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (f g h : C(Iic t, ℝ)) :
    letI := horizon_compact t
    ∀ (n : ℕ) (s : Iic t),
      |((picardStep b hb t x₀ f)^[n] g) s - ((picardStep b hb t x₀ f)^[n] h) s| ≤
        (L * (((s : ℝ≥0) : ℝ))) ^ n / n.factorial * dist g h := by
  let := horizon_compact t
  let P := picardStep b hb t x₀ f
  intro n
  induction n with
  | zero =>
    intro s
    simpa [← Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := g) (g := h) s
  | succ n ih =>
    intro s
    let r := ((s : ℝ≥0) : ℝ)
    have hr0 : 0 ≤ r := (s : ℝ≥0).coe_nonneg
    have hrT : r ≤ (t : ℝ) := s.2
    let u := P^[n] g
    let v := P^[n] h
    let k : ℝ → ℝ := fun z ↦ b z (u (horizonTime t z)) - b z (v (horizonTime t z))
    have hu : Continuous fun z ↦ b z (u (horizonTime t z)) :=
      hb.comp (continuous_id.prodMk (u.continuous.comp (horizonTime_continuous t)))
    have hv : Continuous fun z ↦ b z (v (horizonTime t z)) :=
      hb.comp (continuous_id.prodMk (v.continuous.comp (horizonTime_continuous t)))
    have hk : Continuous k := hu.sub hv
    let c := L ^ (n + 1) / (n.factorial : ℝ) * dist g h
    have hc : Continuous (fun z : ℝ ↦ c * z ^ n) := by fun_prop
    have hEq : (P u) s - (P v) s = ∫ z in 0..r, k z := by
      simp only [P, picardStep, ContinuousMap.coe_mk, k, r]
      rw [intervalIntegral.integral_sub (hu.intervalIntegrable ..) (hv.intervalIntegrable ..)]
      ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change |(P u) s - (P v) s| ≤ _
    rw [hEq]
    calc
      _ ≤ ∫ z in 0..r, |k z| := intervalIntegral.abs_integral_le_integral_abs hr0
      _ ≤ ∫ z in 0..r, c * z ^ n := by
        apply intervalIntegral.integral_mono_on hr0 (hk.abs.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _)
        intro z hz
        have hzT : z ∈ Icc 0 (t : ℝ) := ⟨hz.1, hz.2.trans hrT⟩
        have hi := ih (horizonTime t z)
        rw [horizonTime_real_of_mem t hzT] at hi
        calc
          |k z| ≤ L * |u (horizonTime t z) - v (horizonTime t z)| :=
            hLip z hzT _ _
          _ ≤ L * ((L * z) ^ n / n.factorial * dist g h) :=
            mul_le_mul_of_nonneg_left hi hL
          _ = _ := by
            dsimp [c]
            rw [mul_pow, pow_succ L]
            ring
      _ = _ := by
        change _ = (L * r) ^ (n + 1) / ((n + 1).factorial : ℝ) * dist g h
        rw [intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_succ, mul_pow]
        dsimp [c]
        have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp

/-- Global-in-time existence of the additive Lipschitz solver on each compact horizon. -/
private theorem exists_additive_solver (b : ℝ → ℝ → ℝ)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (t : ℝ≥0) (x₀ L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|) :
    ∃ S : C(Iic t, ℝ) → C(Iic t, ℝ), IsAdditiveSolver b t x₀ S := by
  classical
  have := horizon_compact t
  obtain ⟨n, hn⟩ := FloorSemiring.tendsto_pow_div_factorial_atTop (L * (t : ℝ))
    |>.eventually (gt_mem_nhds zero_lt_one) |>.exists
  let c : ℝ≥0 := ⟨(L * (t : ℝ)) ^ n / n.factorial, by positivity⟩
  have hC (f : C(Iic t, ℝ)) : ContractingWith c (picardStep b hb t x₀ f)^[n] := by
    refine ⟨hn, LipschitzWith.of_dist_le_mul ?_⟩
    intro g h
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro s
    rw [Real.dist_eq]
    calc
      _ ≤ (L * (((s : ℝ≥0) : ℝ))) ^ n / n.factorial * dist g h :=
        picard_iteration_bound b hb t x₀ L hL hLip f g h n s
      _ ≤ (c : ℝ) * dist g h := by
        apply mul_le_mul_of_nonneg_right _ dist_nonneg
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left s.2 hL) n
  have hFixed (f : C(Iic t, ℝ)) : ∃ g, IsFixedPt (picardStep b hb t x₀ f) g :=
    ⟨_, (hC f).isFixedPt_fixedPoint_iterate⟩
  choose S hS using hFixed
  refine ⟨S, ?_⟩
  intro f s hs
  have h := congrArg (fun g : C(Iic t, ℝ) ↦ g (horizonTime t s)) (hS f).eq
  simp only [picardStep, ContinuousMap.coe_mk, horizonTime_real_of_mem t hs] at h
  exact h.symm

/-- Continuous solution paths determine the continuous version of their common driver
on the time interval of the integral equation. -/
private theorem exists_continuous_driver {Ω : Type*} (a : ℝ → ℝ → ℝ)
    (ha : Continuous fun p : ℝ × ℝ ↦ a p.1 p.2)
    (W : ℝ≥0 → Ω → ℝ) (X : Ω → ℝ → ℝ) (t : ℝ≥0) (x₀ : ℝ)
    (hX : AdditiveSolution a W X t x₀) :
    ∀ w, ∃ f : C(Iic t, ℝ), ∀ s : Iic t, f s = W s w := by
  intro w
  let k : ℝ → ℝ := fun r ↦ a r (X w r)
  have hk : Continuous k := ha.comp (continuous_id.prodMk (hX.continuous_path w))
  have hInt : Continuous fun r : ℝ ↦ ∫ z in 0..r, k z := by
    refine continuous_iff_continuousAt.mpr fun r ↦ ?_
    exact (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 r)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).continuousAt
  let f : C(Iic t, ℝ) :=
    { toFun s := X w (((s : ℝ≥0) : ℝ)) - x₀ - ∫ z in 0..(((s : ℝ≥0) : ℝ)), k z
      continuous_toFun := (((hX.continuous_path w).sub continuous_const).sub hInt).comp
        (NNReal.continuous_coe.comp continuous_subtype_val) }
  refine ⟨f, ?_⟩
  intro s
  have h := hX.equation w ((s : ℝ≥0) : ℝ) ⟨(s : ℝ≥0).coe_nonneg, s.2⟩
  rw [Real.toNNReal_coe] at h
  change X w (((s : ℝ≥0) : ℝ)) - x₀ - (∫ z in 0..(((s : ℝ≥0) : ℝ)), k z) = W s w
  dsimp [k]
  linarith

/-- The sample solution agrees on its horizon with the deterministic integral solver
applied to the pathwise continuous driving noise. -/
private theorem solution_matches_solver {Ω : Type*}
    (b : ℝ → ℝ → ℝ) (t : ℝ≥0) (L x₀ : ℝ)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (W : ℝ≥0 → Ω → ℝ) (Y : Ω → ℝ → ℝ) (hY : AdditiveSolution b W Y t x₀)
    (S : C(Iic t, ℝ) → C(Iic t, ℝ)) (hS : IsAdditiveSolver b t x₀ S)
    (noise : Ω → C(Iic t, ℝ)) (hNoise : ∀ w s, noise w s = W s w) :
    ∀ w r, r ∈ Icc 0 (t : ℝ) → Y w r = S (noise w) (horizonTime t r) := by
  intro w r hr
  have hDriver (z : ℝ) (hz : z ∈ Icc 0 (t : ℝ)) :
      noise w (horizonTime t z) = W z.toNNReal w := by
    rw [hNoise, horizonTime_coe_of_mem t hz]
  have hBound := additive_solution_bound b (Y w) (fun z ↦ S (noise w) (horizonTime t z))
    (fun z ↦ W z.toNNReal w) (fun z ↦ noise w (horizonTime t z)) L t x₀ 0
    (hY.continuous_path w) ((S (noise w)).continuous.comp (horizonTime_continuous t))
    hb hL hLip (by intro z hz; rw [hDriver z hz, sub_self, abs_zero])
    (hY.equation w) (hS (noise w)) r hr
  have hAbs : |Y w r - S (noise w) (horizonTime t r)| ≤ 0 := by simpa using hBound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hAbs)

private theorem hit_event_restore {Ω : Type*} (t : ℝ≥0)
    (S : C(Iic t, ℝ) → C(Iic t, ℝ)) (A : Set (Iic t → ℝ))
    (hRep : ∀ f : C(Iic t, ℝ), (⇑f : Iic t → ℝ) ∈ A ↔ ∃ s : Iic t, S f s ≤ 0)
    (V : Ω → ℝ → ℝ) (g : Ω → C(Iic t, ℝ))
    (hV : ∀ w r, r ∈ Icc 0 (t : ℝ) → V w r = S (g w) (horizonTime t r)) :
    hitsBy V t = (fun w ↦ (⇑(g w) : Iic t → ℝ)) ⁻¹' A := by
  ext w
  change (∃ r ∈ Icc 0 (t : ℝ), V w r ≤ 0) ↔ (⇑(g w) : Iic t → ℝ) ∈ A
  rw [hRep]
  constructor
  · rintro ⟨r, hr, hVr⟩
    exact ⟨horizonTime t r, (hV w r hr) ▸ hVr⟩
  · rintro ⟨s, hs⟩
    have hs' : (((s : ℝ≥0) : ℝ)) ∈ Icc 0 (t : ℝ) := ⟨(s : ℝ≥0).coe_nonneg, s.2⟩
    refine ⟨(s : ℝ≥0), hs', ?_⟩
    rw [hV w _ hs', horizonTime_of_point]
    exact hs

private theorem hitsBy_measurable_additive_solution {Ω : Type*} [MeasurableSpace Ω]
    (b : ℝ → ℝ → ℝ) (t : ℝ≥0) (L x₀ : ℝ)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (W : ℝ≥0 → Ω → ℝ) (hMeas : ∀ s, Measurable (W s))
    (Y : Ω → ℝ → ℝ) (hY : AdditiveSolution b W Y t x₀) :
    MeasurableSet (hitsBy Y t) := by
  have := horizon_compact t
  obtain ⟨S, hS⟩ := exists_additive_solver b hb t x₀ L hL hLip
  obtain ⟨A, hA, hRep⟩ := continuous_solver_hit_event S
    (additive_solver_continuous b t L x₀ hb hL hLip S hS)
  choose noise hNoise using exists_continuous_driver b hb W Y t x₀ hY
  have hMatch := solution_matches_solver b t L x₀ hb hL hLip W Y hY S hS noise hNoise
  rw [hit_event_restore t S A hRep Y noise hMatch]
  refine (measurable_pi_lambda _ fun s ↦ ?_) hA
  show Measurable fun w ↦ noise w s
  simp_rw [hNoise]
  exact hMeas s

/-- A linear perturbation of a scalar Lipschitz drift gives a Gaussian upper bound for
the probability that the perturbed path has hit the lower threshold while the reference
path has yet to hit. The bound holds on the same underlying Brownian path. -/
private theorem first_hit_drift_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (hMeas : ∀ s, Measurable (W s))
    (t : ℝ≥0) (ε L x₀ : ℝ) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (a b : ℝ → ℝ → ℝ)
    (ha : Continuous fun p : ℝ × ℝ ↦ a p.1 p.2)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (hDiff : ∀ s ∈ Icc 0 (t : ℝ), ∀ x, |a s x - b s x| ≤ ε)
    (hLip : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (X Y : Ω → ℝ → ℝ)
    (hX : AdditiveSolution a W X t x₀) (hY : AdditiveSolution b W Y t x₀) :
    μ.real (hitsBy X t \ hitsBy Y t) ≤ normalShiftGap (ε * Real.sqrt (t : ℝ)) ∧
      normalShiftGap (ε * Real.sqrt (t : ℝ)) ≤
        ε * Real.sqrt (t : ℝ) / Real.sqrt (2 * Real.pi) := by
  by_cases hzero : t = 0
  · subst t
    have hEq : hitsBy X 0 = hitsBy Y 0 := by
      ext w
      simp [hitsBy, hX.initial, hY.initial]
    simp [hEq, normalShiftGap]
  have ht : 0 < t := pos_of_ne_zero hzero
  have := horizon_compact t
  obtain ⟨S, hS⟩ := exists_additive_solver b hb t x₀ L hL hLip
  obtain ⟨A, hA, hRep⟩ := continuous_solver_hit_event S
    (additive_solver_continuous b t L x₀ hb hL hLip S hS)
  choose noise hNoise using exists_continuous_driver a ha W X t x₀ hX
  let lowerNoise (w : Ω) : C(Iic t, ℝ) :=
    { toFun s := noise w s - ε * (((s : ℝ≥0) : ℝ))
      continuous_toFun := (noise w).continuous.sub
        (continuous_const.mul (NNReal.continuous_coe.comp continuous_subtype_val)) }
  let U (w : Ω) (r : ℝ) := S (lowerNoise w) (horizonTime t r)
  have hDriver (w : Ω) (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
      noise w (horizonTime t r) = W r.toNNReal w := by
    rw [hNoise, horizonTime_coe_of_mem t hr]
  have hLowDriver (w : Ω) (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
      lowerNoise w (horizonTime t r) = W r.toNNReal w - ε * r := by
    change noise w (horizonTime t r) - ε * (((horizonTime t r : ℝ≥0)) : ℝ) = _
    rw [hDriver w r hr, horizonTime_real_of_mem t hr]
  have hUcont (w : Ω) : Continuous (U w) :=
    (S (lowerNoise w)).continuous.comp (horizonTime_continuous t)
  have hW0 (w : Ω) : W 0 w = 0 := by
    have h := hX.equation w 0 ⟨le_rfl, t.coe_nonneg⟩
    simp only [hX.initial, Real.toNNReal_zero, intervalIntegral.integral_same, add_zero] at h
    linarith
  have hU : AdditiveSolution (fun r x ↦ b r x - ε) W U t x₀ := by
    refine ⟨hUcont, ?_, ?_⟩
    · intro w
      have h := hS (lowerNoise w) 0 ⟨le_rfl, t.coe_nonneg⟩
      rw [hLowDriver w 0 ⟨le_rfl, t.coe_nonneg⟩] at h
      simpa [U, hW0] using h
    · intro w r hr
      have h := hS (lowerNoise w) r hr
      rw [hLowDriver w r hr] at h
      change U w r = x₀ + W r.toNNReal w + ∫ z in 0..r, b z (U w z) - ε
      have hCont : Continuous (fun z ↦ b z (U w z)) :=
        hb.comp (continuous_id.prodMk (hUcont w))
      rw [intervalIntegral.integral_sub (hCont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      change U w r = x₀ + (W r.toNNReal w - ε * r) + ∫ z in 0..r, b z (U w z) at h
      linarith
  have hYfrom := solution_matches_solver b t L x₀ hb hL hLip W Y hY S hS noise hNoise
  have hEventY : hitsBy Y t = (fun w (s : Iic t) ↦ W s w) ⁻¹' A := by
    have hco : (fun w ↦ (⇑(noise w) : Iic t → ℝ)) = fun w (s : Iic t) ↦ W s w := by
      ext w s
      exact hNoise w s
    exact (hit_event_restore t S A hRep Y noise hYfrom).trans (congrArg (fun f ↦ f ⁻¹' A) hco)
  have hEventU : hitsBy U t =
      (fun w (s : Iic t) ↦ W s w - ε * ((s : ℝ≥0) : ℝ)) ⁻¹' A := by
    have hco : (fun w ↦ (⇑(lowerNoise w) : Iic t → ℝ)) =
        fun w (s : Iic t) ↦ W s w - ε * ((s : ℝ≥0) : ℝ) := by
      ext w s
      change noise w s - ε * ((s : ℝ≥0) : ℝ) = _
      rw [hNoise]
    exact (hit_event_restore t S A hRep U lowerNoise (fun _ _ _ ↦ rfl)).trans (congrArg (fun f ↦ f ⁻¹' A) hco)
  exact brownian_drift_hit_stability μ W hW hMeas t ht ε L x₀ hε a b ha hb hDiff hLip
    X Y U hX hY hU A hA hEventY hEventU

/-- The coupled event is measurable, and the linear bound is uniform over any fixed
terminal window. -/
private theorem first_hit_drift_bound_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (hMeas : ∀ s, Measurable (W s))
    (t : ℝ≥0) (ε L x₀ : ℝ) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (a b : ℝ → ℝ → ℝ)
    (ha : Continuous fun p : ℝ × ℝ ↦ a p.1 p.2)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (hDiff : ∀ s ∈ Icc 0 (t : ℝ), ∀ x, |a s x - b s x| ≤ ε)
    (hLipA : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |a s y - a s x| ≤ L * |y - x|)
    (hLipB : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (X Y : Ω → ℝ → ℝ)
    (hX : AdditiveSolution a W X t x₀) (hY : AdditiveSolution b W Y t x₀) :
    MeasurableSet (hitsBy X t \ hitsBy Y t) ∧
      μ.real (hitsBy X t \ hitsBy Y t) ≤ normalShiftGap (ε * Real.sqrt (t : ℝ)) ∧
      normalShiftGap (ε * Real.sqrt (t : ℝ)) ≤
        ε * Real.sqrt (t : ℝ) / Real.sqrt (2 * Real.pi) ∧
      ∀ T : ℝ≥0, t ≤ T →
        μ.real (hitsBy X t \ hitsBy Y t) ≤ ε * Real.sqrt (T : ℝ) / Real.sqrt (2 * Real.pi) := by
  have hMeasX := hitsBy_measurable_additive_solution a t L x₀ ha hL hLipA W hMeas X hX
  have hMeasY := hitsBy_measurable_additive_solution b t L x₀ hb hL hLipB W hMeas Y hY
  obtain ⟨h1, h2⟩ := first_hit_drift_bound μ W hW hMeas t ε L x₀ hε hL a b ha hb hDiff hLipB
    X Y hX hY
  refine ⟨hMeasX.diff hMeasY, h1, h2, ?_⟩
  intro T ht
  refine (h1.trans h2).trans ?_
  gcongr

end DriftHitting

theorem OMA.solution : type_of% @OMA.S_mo_470730.main := by
  exact @DriftHitting.first_hit_drift_bound_uniform
