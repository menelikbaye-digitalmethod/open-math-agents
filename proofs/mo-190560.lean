import OMAStatements.S_mo_190560

open MeasureTheory Set Filter
open scoped Convolution Topology

open OMA.S_mo_190560

private noncomputable def beta (u v t : ℝ) : ℝ := t ^ (u - 1) * (1 - t) ^ (v - 1)

private theorem beta_real {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (beta u v) (Ioo (0 : ℝ) 1) ∧
      (∫ t in Ioo (0 : ℝ) 1, beta u v t) = Real.Gamma u * Real.Gamma v / Real.Gamma (u+v) := by
  let f (t : ℝ) : ℂ := (t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1)
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : f t = (beta u v t : ℂ) := by
    unfold f beta
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast
    rfl
  have hu' : 0 < (u : ℂ).re := by simpa using hu
  have hv' : 0 < (v : ℂ).re := by simpa using hv
  have hi : IntegrableOn f (Ioo (0 : ℝ) 1) :=
    ((Complex.betaIntegral_convergent hu' hv').1 : IntegrableOn f (Ioc 0 1)).mono_set Ioo_subset_Ioc_self
  constructor
  · have hre : IntegrableOn (fun t => (f t).re) (Ioo (0 : ℝ) 1) := hi.re
    refine hre.congr_fun (fun t ht => ?_) measurableSet_Ioo
    change (f t).re = beta u v t
    rw [he t ht, Complex.ofReal_re]
  · apply Complex.ofReal_injective
    have H := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) hu' hv'
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at H
    rw [← integral_complex_ofReal (μ := volume.restrict (Ioo (0 : ℝ) 1)) (f := beta u v)]
    convert (setIntegral_congr_fun measurableSet_Ioo he).symm.trans H using 1
    simp [← Complex.ofReal_add, Complex.Gamma_ofReal]

private theorem exp_image : (fun x : ℝ => Real.exp (-x)) '' Ioi 0 = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
  · intro hy
    refine ⟨-Real.log y, neg_pos.mpr (Real.log_neg hy.1 hy.2), ?_⟩
    simp [Real.exp_log hy.1]

private noncomputable def tilt (s : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => Real.exp (-s * x) * f x

private theorem beta_laplace {p : ℝ × ℝ} (s : ℝ) (hp : 0 < p.1 + s) (hq : 0 < p.2) :
    Integrable (tilt s (logBeta p)) ∧ (∫ x, tilt s (logBeta p) x) = ratio s p := by
  obtain ⟨hb, hB⟩ := beta_real hp hq
  have hd (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) (Ioi 0) x := by
    simpa [id_eq] using (((hasDerivAt_id x).neg).exp).hasDerivWithinAt (s := Ioi 0)
  have hinj : InjOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
    intro x hx y hy he
    exact neg_injective (Real.exp_injective he)
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hd hinj (beta (p.1+s) p.2)
  have hI := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hd hinj (beta (p.1+s) p.2)
  rw [exp_image] at hi hI
  have he (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      tilt s (logBeta p) x = |(-Real.exp (-x))| • beta (p.1+s) p.2 (Real.exp (-x)) / Real.Gamma p.2 := by
    simp only [tilt, logBeta, indicator_of_mem hx, abs_neg, abs_of_nonneg (Real.exp_nonneg _),
      smul_eq_mul, beta, ← Real.exp_mul]
    have H : Real.exp (-s*x) * Real.exp (-p.1*x) =
        Real.exp (-x) * Real.exp (-x*(p.1+s-1)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      _ = (Real.exp (-s*x) * Real.exp (-p.1*x)) *
          ((1 - Real.exp (-x)) ^ (p.2 - 1) / Real.Gamma p.2) := by ring
      _ = _ := by rw [H]; ring
  have hInd : tilt s (logBeta p) = (Ioi (0 : ℝ)).indicator
      (fun x => |(-Real.exp (-x))| • beta (p.1+s) p.2 (Real.exp (-x)) / Real.Gamma p.2) := by
    funext x
    by_cases h : x ∈ Ioi (0 : ℝ)
    · simpa only [indicator_of_mem h] using he x h
    · simp [tilt, logBeta, h]
  constructor
  · rw [hInd, integrable_indicator_iff measurableSet_Ioi]
    exact (hi.mp hb).div_const _
  · rw [hInd, integral_indicator measurableSet_Ioi, integral_div, ← hI, hB]
    unfold ratio
    rw [show p.1 + s + p.2 = p.1 + p.2 + s by ring]
    have hG := (Real.Gamma_pos_of_pos hq).ne'
    field_simp [hG]

private theorem tilt_convolve (s : ℝ) (f g : ℝ → ℝ) :
    tilt s (convolve f g) = convolve (tilt s f) (tilt s g) := by
  funext x
  simp only [tilt, convolve, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_const_mul]
  congr 1
  funext t
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

private theorem density_laplace (s : ℝ) (p : ℝ × ℝ) (ps : List (ℝ × ℝ))
    (h : ∀ q ∈ p :: ps, 0 < q.1+s ∧ 0 < q.2) :
    Integrable (tilt s (logDensity p ps)) ∧ (∫ x, tilt s (logDensity p ps) x) = gammaProduct s p ps := by
  induction ps generalizing p with
  | nil =>
    have ⟨hp,hq⟩ := h p (by simp)
    simpa [logDensity, gammaProduct] using beta_laplace s hp hq
  | cons q qs ih =>
    obtain ⟨hp,hq⟩ := h p (by simp)
    obtain ⟨hi, hI⟩ := beta_laplace s hp hq
    obtain ⟨hj, hJ⟩ := ih q (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [logDensity, tilt_convolve]
    refine ⟨hi.integrable_convolution _ hj, ?_⟩
    rw [convolve, integral_convolution _ hi hj, ContinuousLinearMap.mul_apply', hI, hJ]
    simp [gammaProduct]

private theorem logBeta_nonneg (p : ℝ × ℝ) (hp : 0 < p.2) (x : ℝ) :
    0 ≤ logBeta p x := by
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · have h : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
    simp only [logBeta, indicator_of_mem hx]
    exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg h.le _)) (Real.Gamma_pos_of_pos hp).le
  · simp [logBeta, hx]

private theorem density_nonneg (p : ℝ × ℝ) (ps : List (ℝ × ℝ))
    (h : ∀ q ∈ p :: ps, 0 < q.2) (x : ℝ) : 0 ≤ logDensity p ps x := by
  induction ps generalizing p x with
  | nil => exact logBeta_nonneg p (h p (by simp)) x
  | cons q qs ih =>
    rw [logDensity, convolve, MeasureTheory.convolution_def]
    apply integral_nonneg
    intro t
    exact mul_nonneg (logBeta_nonneg p (h p (by simp)) t)
      (ih q (fun r hr => h r (List.mem_cons_of_mem _ hr)) (x-t))

private theorem density_causal (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) {x : ℝ} (hx : x ≤ 0) :
    logDensity p ps x = 0 := by
  induction ps generalizing p x with
  | nil =>
    have hx' : x ∉ Ioi (0 : ℝ) := not_lt.mpr hx
    change logBeta p x = 0
    unfold logBeta
    rw [indicator_of_notMem hx']
  | cons q qs ih =>
    rw [logDensity, convolve, MeasureTheory.convolution_def]
    apply integral_eq_zero_of_ae
    filter_upwards with t
    simp only [ContinuousLinearMap.mul_apply']
    by_cases ht : 0 < t
    · simp [ih q (by linarith : x-t ≤ 0)]
    · have hmem : t ∉ Ioi (0 : ℝ) := ht
      simp [logBeta, hmem]

private theorem density_laplace_on (s : ℝ) (p : ℝ × ℝ) (ps : List (ℝ × ℝ))
    (h : ∀ q ∈ p :: ps, 0 < q.1+s ∧ 0 < q.2) :
    IntegrableOn (tilt s (logDensity p ps)) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), tilt s (logDensity p ps) x) = gammaProduct s p ps := by
  have ⟨hi,hI⟩ := density_laplace s p ps h
  refine ⟨hi.integrableOn, ?_⟩
  rw [← integral_indicator measurableSet_Ioi, ← hI]
  congr 1
  funext x
  by_cases hx : 0 < x
  · exact indicator_of_mem hx _
  · have hx' : x ∉ Ioi (0:ℝ) := hx
    simp [tilt, hx', density_causal p ps (not_lt.mp hx)]

private noncomputable def logKernel (h t : ℝ) : ℝ :=
  Real.exp (-t) * (1 - Real.exp (-h*t)) / t

private theorem kernel_nonneg {h : ℝ} (hh : 0 ≤ h) {t : ℝ} (ht : 0 < t) :
    0 ≤ logKernel h t := by
  have hb : Real.exp (-h*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hb)) ht.le

private theorem kernel_le {h : ℝ} {t : ℝ} (ht : 0 < t) :
    logKernel h t ≤ Real.exp (-t) * h := by
  have hb : 1 - Real.exp (-h*t) ≤ h*t := by linarith [Real.add_one_le_exp (-h*t)]
  apply (div_le_iff₀ ht).mpr
  calc
    _ ≤ Real.exp (-t) * (h*t) := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
    _ = _ := by ring

private theorem kernel_integrable {h : ℝ} (hh : 0 ≤ h) :
    IntegrableOn (logKernel h) (Ioi (0 : ℝ)) := by
  apply Integrable.mono' ((integrableOn_exp_neg_Ioi 0).mul_const h)
  · exact (show Measurable (logKernel h) by unfold logKernel; fun_prop).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht => by rw [Real.norm_of_nonneg (kernel_nonneg hh ht)]; exact kernel_le ht

private theorem frullani {h : ℝ} (hh : 0 ≤ h) :
    (∫ t in Ioi (0 : ℝ), logKernel h t) = Real.log (1+h) := by
  let f (t : ℝ) := Real.exp (-t)
  have hf : Continuous f := by unfold f; fun_prop
  have he (t : ℝ) : t⁻¹ • (f (1*t) - f ((1+h)*t)) = logKernel h t := by
    simp only [smul_eq_mul, f, one_mul, neg_mul, neg_add, add_mul, Real.exp_add, logKernel, div_eq_mul_inv]
    ring
  have h0 : Tendsto f (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) := by
    have H := (hf.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Ioi 0) ≤ 𝓝 0)
    rw [show f 0 = 1 by simp [f]] at H
    exact H
  have H := Frullani.integral_Ioi_eq (f := f) (a := 1) (b := 1+h) (L := 1) (R := 0)
    (hf.locallyIntegrable.locallyIntegrableOn _) one_pos (by linarith) h0
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  simpa only [he, div_one, sub_zero, smul_eq_mul, mul_one] using H (by simpa only [he] using kernel_integrable hh)

private theorem evaluate_log (a σ : ℝ) (ha : 0 < a) (hσ : 0 < σ)
    (p : ℝ × ℝ) (ps : List (ℝ × ℝ))
    (hp : ∀ q ∈ p :: ps, σ < q.1 ∧ 0 < q.2) :
    IntegrableOn (fun x => Real.log (1+a*x) * logDensity p ps x) (Ioi (0 : ℝ)) ∧
    IntegrableOn (gammaIntegrand a p ps) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), Real.log (1+a*x) * logDensity p ps x) =
      (∫ t in Ioi (0 : ℝ), gammaIntegrand a p ps t) ∧
    ∀ t : ℝ, 0 < t →
      0 ≤ gammaIntegrand a p ps t ∧
      gammaIntegrand a p ps t ≤ Real.exp (-t) * (a / σ * gammaProduct (-σ) p ps) ∧
      gammaIntegrand a p ps t ≤ Real.exp (-t) / t * gammaProduct 0 p ps := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let G := logDensity p ps
  let F (t x : ℝ) := logKernel (a*x) t * G x
  have hG (x : ℝ) : 0 ≤ G x := density_nonneg p ps (fun q hq => (hp q hq).2) x
  have hL (s : ℝ) (hs : -σ ≤ s) := density_laplace_on s p ps
    (fun q hq => ⟨by linarith [(hp q hq).1], (hp q hq).2⟩)
  have hzero : tilt 0 G = G := by funext x; simp [tilt]
  have hGint : Integrable G ν := by
    have h := (hL 0 (by linarith)).1
    change Integrable (tilt 0 G) ν at h
    rwa [hzero] at h
  have hM0 : ∫ x, G x ∂ν = gammaProduct 0 p ps := by
    simpa [tilt, G, ν] using (hL 0 (by linarith)).2
  have hMoment : Integrable (tilt (-σ) G) ν := (hL (-σ) le_rfl).1
  have hM : ∫ x, tilt (-σ) G x ∂ν = gammaProduct (-σ) p ps := (hL (-σ) le_rfl).2
  have hExp : Integrable (fun t : ℝ => Real.exp (-t)) ν := integrableOn_exp_neg_Ioi 0
  have hdom (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
      F t x ≤ Real.exp (-t) * (a/σ * tilt (-σ) G x) := by
    have hb : σ*x ≤ Real.exp (σ*x) := by linarith [Real.add_one_le_exp (σ*x)]
    calc
      F t x ≤ (Real.exp (-t) * (a*x)) * G x := mul_le_mul_of_nonneg_right (kernel_le ht) (hG x)
      _ ≤ (Real.exp (-t) * (a*(Real.exp (σ*x)/σ))) * G x := by
        have h1 : x ≤ Real.exp (σ*x) / σ := (le_div_iff₀ hσ).mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 ha.le) (Real.exp_nonneg _)) (hG x)
      _ = _ := by simp only [tilt, neg_neg]; ring
  have hf0 {t x : ℝ} (ht : 0 < t) (hx : 0 < x) : 0 ≤ F t x :=
    mul_nonneg (kernel_nonneg (mul_nonneg ha.le hx.le) ht) (hG x)
  have hMeas : Measurable fun z : ℝ × ℝ => logKernel (a*z.2) z.1 := by
    unfold logKernel
    fun_prop
  have hprod : Integrable (Function.uncurry F) (ν.prod ν) := by
    apply Integrable.mono' (hExp.mul_prod (hMoment.const_mul (a/σ)))
    · exact hMeas.aestronglyMeasurable.mul hGint.aestronglyMeasurable.comp_snd
    · have hset : MeasurableSet ((Ioi (0 : ℝ)) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
      dsimp only [ν]
      rw [Measure.prod_restrict, ae_restrict_iff' hset]
      filter_upwards with z hz
      exact (Real.norm_of_nonneg (hf0 hz.1 hz.2)).trans_le (hdom _ _ hz.1 hz.2)
  have hX (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      (∫ t, F t x ∂ν) = Real.log (1+a*x) * G x := by
    unfold F
    rw [integral_mul_const, frullani (mul_nonneg ha.le (le_of_lt hx))]
  have hT (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (∫ x, F t x ∂ν) = gammaIntegrand a p ps t := by
    have hs : -σ ≤ a*t := by linarith [mul_nonneg ha.le (le_of_lt ht)]
    have ⟨hi,hI⟩ := hL (a*t) hs
    have hfact (x : ℝ) : F t x = Real.exp (-t) / t * (G x - tilt (a*t) G x) := by
      simp only [F, logKernel, tilt]
      rw [show -(a*x)*t = -(a*t)*x by ring]
      ring
    simp_rw [hfact]
    rw [integral_const_mul, integral_sub hGint hi, hM0, hI]
    rfl
  have hTInt : Integrable (gammaIntegrand a p ps) ν := by
    have hi : IntegrableOn (fun t => ∫ x, F t x ∂ν) (Ioi (0 : ℝ)) := hprod.integral_prod_left
    exact hi.congr_fun hT measurableSet_Ioi
  have hXInt : IntegrableOn (fun x => Real.log (1+a*x) * G x) (Ioi (0 : ℝ)) := by
    have hi : IntegrableOn (fun x => ∫ t, F t x ∂ν) (Ioi (0 : ℝ)) := hprod.integral_prod_right
    exact hi.congr_fun hX measurableSet_Ioi
  refine ⟨hXInt, hTInt, ?_, ?_⟩
  · calc
      (∫ x, Real.log (1+a*x)*G x ∂ν) = ∫ x, ∫ t, F t x ∂ν ∂ν :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => (hX x hx).symm
      _ = ∫ t, ∫ x, F t x ∂ν ∂ν := (integral_integral_swap hprod).symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioi hT
  · intro t ht
    have ht' : t ∈ Ioi (0 : ℝ) := ht
    have hFit : Integrable (fun x => F t x) ν := by
      apply Integrable.mono' ((hMoment.const_mul (a/σ)).const_mul (Real.exp (-t)))
      · have hp : Measurable (fun x : ℝ => (t,x)) := by fun_prop
        have hk : Measurable (fun x => logKernel (a*x) t) := hMeas.comp hp
        exact hk.aestronglyMeasurable.mul hGint.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with x hx
        exact (Real.norm_of_nonneg (hf0 ht hx)).trans_le (hdom _ _ ht hx)
    rw [← hT t ht']
    refine ⟨?_, ?_, ?_⟩
    · apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with x hx
      exact hf0 ht hx
    · rw [← hM, ← integral_const_mul, ← integral_const_mul]
      apply integral_mono_ae hFit ((hMoment.const_mul _).const_mul _)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with x hx
      exact hdom t x ht hx
    · rw [← hM0, ← integral_const_mul]
      apply integral_mono_ae hFit (hGint.const_mul _)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with x _hx
      unfold F logKernel
      have hb : (1 - Real.exp (-(a*x)*t)) ≤ 1 := by linarith [Real.exp_nonneg (-(a*x)*t)]
      have hB := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (-t))) ht.le
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using hB) (hG x)

private theorem cutoff_bound (F : ℝ → ℝ) (A B ε T : ℝ)
    (hε : 0 < ε) (hT : ε ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : IntegrableOn F (Ioi (0 : ℝ)))
    (h : ∀ t : ℝ, 0 < t →
      0 ≤ F t ∧ F t ≤ Real.exp (-t)*A ∧ F t ≤ Real.exp (-t)/t*B) :
    0 ≤ (∫ t in Ioi (0 : ℝ), F t) - (∫ t in Ioc ε T, F t) ∧
      (∫ t in Ioi (0 : ℝ), F t) - (∫ t in Ioc ε T, F t) ≤
        ε*A + Real.exp (-T)/T*B := by
  have ht : 0 < T := hε.trans_le hT
  have hI0 : IntegrableOn F (Ioc 0 ε) := hF.mono_set Ioc_subset_Ioi_self
  have hI' : IntegrableOn F (Ioi ε) := hF.mono_set (Ioi_subset_Ioi hε.le)
  have hI1 : IntegrableOn F (Ioc ε T) := hI'.mono_set Ioc_subset_Ioi_self
  have hI2 : IntegrableOn F (Ioi T) := hI'.mono_set (Ioi_subset_Ioi hT)
  have E0 : (∫ t in Ioi (0 : ℝ), F t) = (∫ t in Ioc 0 ε, F t) + ∫ t in Ioi ε, F t := by
    rw [← Ioc_union_Ioi_eq_Ioi hε.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI0 hI']
  have E1 : (∫ t in Ioi ε, F t) = (∫ t in Ioc ε T, F t) + ∫ t in Ioi T, F t := by
    rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI1 hI2]
  have h0n : 0 ≤ ∫ t in Ioc (0 : ℝ) ε, F t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) ε) measurableSet_Ioc] with t hp
    exact (h t hp.1).1
  have h2n : 0 ≤ ∫ t in Ioi T, F t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi T) measurableSet_Ioi] with t ht'
    exact (h t (ht.trans ht')).1
  have h0 : (∫ t in Ioc (0 : ℝ) ε, F t) ≤ ε*A := by
    have hi : IntegrableOn (fun _ : ℝ => A) (Ioc 0 ε) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    calc
      _ ≤ ∫ t in Ioc (0 : ℝ) ε, A := by
        apply integral_mono_ae hI0 hi
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) ε) measurableSet_Ioc] with t hp
        exact (h t hp.1).2.1.trans
          (mul_le_of_le_one_left hA (Real.exp_le_one_iff.mpr (by linarith [hp.1])))
      _ = _ := by
        rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hε.le, sub_zero, smul_eq_mul]
  have h2 : (∫ t in Ioi T, F t) ≤ Real.exp (-T)/T*B := by
    have hi := (integrableOn_exp_neg_Ioi T).const_mul (B/T)
    calc
      _ ≤ ∫ t in Ioi T, (B/T)*Real.exp (-t) := by
        apply integral_mono_ae hI2 hi
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi T) measurableSet_Ioi] with t ht'
        have ht'' : 0 < t := ht.trans ht'
        calc
          F t ≤ Real.exp (-t) / t * B := (h t ht'').2.2
          _ = (B/t)*Real.exp (-t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB ht ht'.le) (Real.exp_nonneg _)
      _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi]; ring
  rw [E0, E1]
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_190560.main := by
  intro a σ p ps ha hσ hp
  have hL (s : ℝ) (hs : -σ ≤ s) := density_laplace_on s p ps
    (fun q hq => ⟨by linarith [(hp q hq).1], (hp q hq).2⟩)
  obtain ⟨hlog,hint,he,hbounds⟩ := evaluate_log a σ ha hσ p ps hp
  have hM (s : ℝ) (hs : -σ ≤ s) : 0 ≤ gammaProduct s p ps := by
    rw [← (hL s hs).2]
    exact integral_nonneg fun x => mul_nonneg (Real.exp_nonneg _) (density_nonneg p ps (fun q hq => (hp q hq).2) x)
  refine ⟨hL,hlog,hint,he,?_⟩
  intro ε T hε hT
  dsimp only
  rw [he]
  exact cutoff_bound (gammaIntegrand a p ps) _ _ ε T hε hT
    (mul_nonneg (div_nonneg ha.le hσ.le) (hM (-σ) le_rfl)) (hM 0 (by linarith)) hint hbounds
