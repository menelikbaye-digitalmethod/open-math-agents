import OMAStatements.S_mo_411887

namespace OMA.P_mo_411887

open OMA.S_mo_411887 MeasureTheory Set Filter Complex Real
open scoped Topology FourierTransform ContDiff SchwartzMap

private lemma cont_weight (a : ℝ) : Continuous (weight a) := by unfold weight; fun_prop

private lemma majorant {a : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hw : IntegrableOn (fun x => (weight a x)^2) S)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) (hsupp : ∀ᵐ x ∂volume, x ∉ S → f x = 0) :
    Integrable (fun x => weight a x * ‖f x‖) := by
  classical
  let W := S.indicator (weight a)
  have hW : MemLp W 2 volume := by
    apply (memLp_two_iff_integrable_sq ((cont_weight a).aestronglyMeasurable.indicator hS)).mpr
    apply ((integrable_indicator_iff hS).mpr hw).congr
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [W, hx]
  apply (hW.integrable_mul hf.norm).congr
  filter_upwards [hsupp] with x hx
  by_cases hs : x ∈ S <;> simp [W, hs, hx]

private noncomputable def lap (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (z*(x:ℂ))*f x

private theorem lap_analytic {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ} (hf : AEStronglyMeasurable f)
    (hw : Integrable (fun x => weight a x * ‖f x‖)) :
    AnalyticOnNhd ℂ (lap f) {z : ℂ | |z.re| < a} := by
  let U := {z : ℂ | |z.re| < a}
  have ho : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  apply DifferentiableOn.analyticOnNhd _ ho
  intro z hz
  have eb (w : ℂ) (hw' : w ∈ U) (x : ℝ) :
      ‖Complex.exp (w*(x:ℂ))‖ ≤ Real.exp (a*|x|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc
      w.re*x ≤ |w.re*x| := le_abs_self _
      _ = |w.re| * |x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hw') (abs_nonneg _)
  let F (w : ℂ) (x : ℝ) := Complex.exp (w*(x:ℂ))*f x
  let F' (w : ℂ) (x : ℝ) := (Complex.exp (w*(x:ℂ))*(x:ℂ))*f x
  have hm (w : ℂ) : AEStronglyMeasurable (F w) := by
    exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (w*(x:ℂ)))).aestronglyMeasurable.mul hf
  have hm' (w : ℂ) : AEStronglyMeasurable (F' w) := by
    exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (w*(x:ℂ))*(x:ℂ))).aestronglyMeasurable.mul hf
  have hi : Integrable (F z) := by
    apply hw.mono' (hm z)
    filter_upwards with x
    change ‖Complex.exp (z*(x:ℂ))*f x‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (eb z hz x).trans (by dsimp [weight]; nlinarith [mul_nonneg (abs_nonneg x) (Real.exp_pos (a*|x|)).le])
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun x => weight a x * ‖f x‖) (ho.mem_nhds hz) (.of_forall hm) hi (hm' z)
    (ae_of_all _ (fun x w h => by
      simp only [F', norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ Real.exp (a*|x|)*|x| := mul_le_mul_of_nonneg_right (eb w h x) (abs_nonneg x)
        _ ≤ _ := by dsimp [weight]; nlinarith [Real.exp_pos (a*|x|)])) hw
    (ae_of_all _ (fun x w _ => by
      simpa [F, F'] using (((hasDerivAt_id w).mul_const (x:ℂ)).cexp.mul_const (f x))))
  exact hd.2.differentiableAt.differentiableWithinAt

private theorem injectivity {f : ℝ → ℂ} (hf : Integrable f)
    (hzero : ∀ x, 𝓕 f x = 0) : ∀ᵐ x ∂volume, f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro φ hφ hs
  let test : SchwartzMap ℝ ℂ :=
    (hs.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  let u : SchwartzMap ℝ ℂ := 𝓕⁻ test
  have pair : (∫ x : ℝ, 𝓕 f x * u x) = ∫ x : ℝ, f x * 𝓕 u x := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) continuous_fourierChar continuous_inner hf u.integrable
  have hu : 𝓕 u = test := FourierTransform.fourier_fourierInv_eq test
  rw [hu] at pair
  have ht (x : ℝ) : test x = (φ x : ℂ) := rfl
  simpa [hzero, ht, Complex.real_smul, mul_comm] using pair.symm

end OMA.P_mo_411887

open OMA.S_mo_411887 OMA.P_mo_411887 MeasureTheory Set Filter Complex Real in
open scoped FourierTransform Topology in
theorem OMA.solution : type_of% @OMA.S_mo_411887.main := by
  constructor
  · intro S hS a
    exact ((cont_weight a).pow 2).continuousOn.integrableOn_compact hS
  constructor
  · let W (x : ℝ) := (weight 1 x)^2
    let μ := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (W x))
    have iffint (S : Set ℝ) (hS : MeasurableSet S) : IntegrableOn W S ↔ μ S < ⊤ := by
      rw [show μ S = _ from MeasureTheory.withDensity_apply _ hS]
      exact ⟨fun h => (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg (weight 1 x)))).mp h.2,
        fun h => ⟨((cont_weight 1).pow 2).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg (weight 1 x)))).mpr h⟩⟩
    letI : IsFiniteMeasureOnCompacts μ := ⟨fun {_} h => (iffint _ h.measurableSet).mp (((cont_weight 1).pow 2).continuousOn.integrableOn_compact h)⟩
    let P := range (fun n : ℕ => (n:ℝ))
    have hnull : μ P = 0 := (Set.countable_range _).measure_zero μ
    obtain ⟨U, hsub, hopen, hfin⟩ := P.exists_isOpen_lt_of_lt (μ := μ) 1 (hnull.trans_lt zero_lt_one)
    exact ⟨U, hopen, fun n => hsub ⟨n,rfl⟩, (iffint U hopen.measurableSet).mpr (hfin.trans (by simp))⟩
  intro S hS a ha hw f hf hs hn
  have hmaj := majorant hS hw hf hs
  have hfi : Integrable f := by
    apply hmaj.mono' hf.aestronglyMeasurable
    filter_upwards with x
    have he : 1 ≤ Real.exp (a*|x|) := Real.one_le_exp (mul_nonneg ha.le (abs_nonneg _))
    have hw' : 1 ≤ weight a x := by dsimp [weight]; nlinarith [mul_nonneg (abs_nonneg x) (Real.exp_pos (a*|x|)).le]
    simpa using mul_le_mul_of_nonneg_right hw' (norm_nonneg (f x))
  let arg (t : ℝ) : ℂ := (-2 * (Real.pi:ℂ) * (t:ℂ)) * Complex.I
  have eq : (𝓕 f : ℝ → ℂ) = (lap f) ∘ arg := by
    funext t
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Function.comp_apply, lap, arg, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    congr 2
    ring
  have hana : AnalyticOnNhd ℝ (𝓕 f) univ := by
    rw [eq]
    intro t _
    have hmem : |(arg t).re| < a := by simpa [arg] using ha
    apply (lap_analytic ha hf.aestronglyMeasurable hmaj (arg t) hmem).restrictScalars.comp
    exact (analyticAt_const.mul (Complex.ofRealCLM.analyticAt t)).mul analyticAt_const
  refine ⟨hfi, hana, ?_⟩
  obtain hzero | hgood := hana.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ
  · exact False.elim (hn (injectivity hfi (fun x => hzero (Set.mem_univ x))))
  · have h := (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ) hgood
    rw [Measure.restrict_univ] at h
    have hnz : ∀ᵐ x ∂volume, 𝓕 f x ≠ 0 := h
    simpa only [not_not] using ae_iff.mp hnz

