import OMAStatements.S_mo_283824

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace

namespace MO283824Proof

private lemma kl_le_neg_sq {r q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    r ^ 2 * Real.log (q ^ 2 / r ^ 2) +
      (1 - r ^ 2) * Real.log ((1 - q ^ 2) / (1 - r ^ 2)) ≤ -(q - r) ^ 2 := by
  let F : ℝ → ℝ := fun x =>
    r ^ 2 * Real.log (x ^ 2 / r ^ 2) +
      (1 - r ^ 2) * Real.log ((1 - x ^ 2) / (1 - r ^ 2)) + (x - r) ^ 2
  let d : ℝ → ℝ := fun x =>
    2 * (x - r) * (1 - (x + r) / (x * (1 - x ^ 2)))
  have hFr : F r = 0 := by
    simp only [F]
    rw [div_self (by positivity), div_self (by nlinarith), Real.log_one]
    ring
  have h_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (d x) x := fun x hx => by
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hr2 : r ^ 2 ≠ 0 := by positivity
    have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr0, hr1]
    have h_pos1 : x ^ 2 / r ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hx0) hr2
    have h_pos2 : (1 - x ^ 2) / (1 - r ^ 2) ≠ 0 := div_ne_zero hx1 h1r2
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 / r ^ 2) (2 * x / r ^ 2) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const (r ^ 2))
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) / (1 - r ^ 2)) ((-2 * x) / (1 - r ^ 2)) x := by
      have h : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
      simpa [neg_mul] using h.div_const (1 - r ^ 2)
    have hd3 : HasDerivAt (fun t : ℝ => (t - r) ^ 2) (2 * (x - r)) x := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have h2 : HasDerivAt (fun t : ℝ => 2 * r * t) (2 * r) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * r)
      have h3 : HasDerivAt (fun _ : ℝ => r ^ 2) 0 x := hasDerivAt_const x (r ^ 2)
      have h123 := (h1.sub h2).add h3
      have hfun : (fun t : ℝ => (t - r) ^ 2) =
          ((fun t : ℝ => t ^ 2) - fun t : ℝ => 2 * r * t) + fun _ : ℝ => r ^ 2 := by
        ext t; simp only [Pi.add_apply, Pi.sub_apply]; ring
      have hder : 2 * (x - r) = 2 * x - 2 * r + 0 := by ring
      rw [hfun, hder]
      exact h123
    have h_sum := ((hd1.log h_pos1).const_mul (r ^ 2)).add
      ((hd2.log h_pos2).const_mul (1 - r ^ 2)) |>.add hd3
    have hden : x * (1 - x ^ 2) ≠ 0 := mul_ne_zero hx0 hx1
    have h_alg : r ^ 2 * (2 * x / r ^ 2 / (x ^ 2 / r ^ 2)) +
        (1 - r ^ 2) * (-2 * x / (1 - r ^ 2) / ((1 - x ^ 2) / (1 - r ^ 2))) +
        2 * (x - r) = d x := by
      dsimp only [d]
      field_simp
      ring
    rw [← h_alg]
    exact h_sum
  have h_cont_Ioo : ContinuousOn F (Set.Ioo (0 : ℝ) 1) := fun x hx =>
    (h_deriv x hx).continuousAt.continuousWithinAt
  have h_factor_neg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 1 - (x + r) / (x * (1 - x ^ 2)) < 0 := fun x hx => by
    have h_den_pos : 0 < x * (1 - x ^ 2) := mul_pos hx.1 (by nlinarith [hx.1, hx.2])
    have h_lt : x * (1 - x ^ 2) < x + r := by nlinarith [hx.1, hx.2, hr0]
    rw [sub_lt_zero, one_lt_div h_den_pos]
    exact h_lt
  suffices hF : F q ≤ 0 by
    dsimp only [F] at hF
    linarith
  rcases lt_trichotomy q r with hqr | rfl | hrq
  · have hsub : Set.Icc q r ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
      ⟨lt_of_lt_of_le hq0 hx.1, lt_of_le_of_lt hx.2 hr1⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F d hqr (h_cont_Ioo.mono hsub)
      (fun x hx => h_deriv x (hsub (Set.Ioo_subset_Icc_self hx)))
    have hcd : 0 ≤ d c := by
      dsimp only [d]
      have hfac := h_factor_neg c (hsub (Set.Ioo_subset_Icc_self hc))
      have hcr : c - r < 0 := sub_neg.mpr hc.2
      nlinarith
    rw [hFr, zero_sub] at hslope
    have hrq_pos : 0 < r - q := sub_pos.mpr hqr
    have h_neg_fq : 0 ≤ -F q := (div_nonneg_iff.mp (hslope ▸ hcd)).elim
      (fun h => h.1) (fun h => by linarith)
    linarith
  · rw [hFr]
  · have hsub : Set.Icc r q ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
      ⟨lt_of_lt_of_le hr0 hx.1, lt_of_le_of_lt hx.2 hq1⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F d hrq (h_cont_Ioo.mono hsub)
      (fun x hx => h_deriv x (hsub (Set.Ioo_subset_Icc_self hx)))
    have hcd : d c ≤ 0 := by
      dsimp only [d]
      have hfac := h_factor_neg c (hsub (Set.Ioo_subset_Icc_self hc))
      have hcr : 0 < c - r := sub_pos.mpr hc.1
      nlinarith
    rw [hFr, sub_zero] at hslope
    have hqr_pos : 0 < q - r := sub_pos.mpr hrq
    have hdiv : F q / (q - r) ≤ 0 := hslope ▸ hcd
    exact nonpos_of_mul_nonpos_left (by rwa [div_eq_mul_inv] at hdiv) (inv_pos.mpr hqr_pos)

private lemma integrable_exp_mul_sq_gaussianReal {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (a * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have h_eq : (fun x : ℝ => Real.exp (a * x ^ 2) * (gaussianPDF 0 1 x).toReal) =
      fun x : ℝ => (√(2 * π))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2) := by
    ext x
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2))]
    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [h_eq]
  exact (integrable_exp_neg_mul_sq (by linarith : 0 < 1 / 2 - a)).const_mul _

private lemma integral_exp_mul_sq_gaussianReal {a : ℝ} (ha : a < 1 / 2) :
    ∫ x : ℝ, Real.exp (a * x ^ 2) ∂(gaussianReal 0 1) = (1 - 2 * a) ^ (-(1 / 2 : ℝ)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h_eq : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (a * x ^ 2)) =
      fun x : ℝ => (√(2 * π))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2) := by
    ext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  rw [h_eq, integral_const_mul, integral_gaussian (1 / 2 - a)]
  have h_pos_pi : 0 < 2 * π := by positivity
  have h_pos_a : 0 < 1 - 2 * a := by linarith
  have h_div : π / (1 / 2 - a) = (2 * π) / (1 - 2 * a) := by
    field_simp
  rw [h_div, Real.sqrt_div h_pos_pi.le, ← mul_div_assoc,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr h_pos_pi), one_div, Real.sqrt_eq_rpow,
    ← Real.rpow_neg h_pos_a.le]

private lemma pi_gaussianReal_eq_withDensity (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      volume.withDensity (fun x : Fin n → ℝ =>
        ENNReal.ofReal ((√(2 * π))⁻¹ ^ n * Real.exp (- (∑ i : Fin n, x i ^ 2) / 2))) := by
  let g : (Fin n → ℝ) → ℝ := fun x =>
    (√(2 * π))⁻¹ ^ n * Real.exp (- (∑ i : Fin n, x i ^ 2) / 2)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => by dsimp only [g]; positivity
  have hg_meas : Measurable (fun x => ENNReal.ofReal (g x)) := by fun_prop
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (g x)) =
      fun x => ENNReal.ofReal (∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      have hxi : ∀ i, x i ∈ s i := fun i => hx i trivial
      have hprod : ∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (x i) = g x := by
        rw [Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (hxi i) (gaussianPDFReal 0 1)]
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one,
          sub_zero, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Real.exp_sum]
        dsimp only [g]
        congr 2
        rw [← Finset.sum_div, Finset.sum_neg_distrib]
      rw [hprod]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      have hprod0 : ∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ (gaussianPDFReal 0 1))
      rw [hprod0, ENNReal.ofReal_zero]
  have hf_int : ∀ i : Fin n, Integrable ((s i).indicator (gaussianPDFReal 0 1)) volume := fun i =>
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hprod_int : Integrable (fun x : Fin n → ℝ =>
      ∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (x i)) volume :=
    Integrable.fintype_prod hf_int
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hind,
    ← ofReal_integral_eq_lintegral_ofReal hprod_int
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ =>
        Set.indicator_nonneg (fun t _ => gaussianPDFReal_nonneg 0 1 t) _),
    integral_fintype_prod_volume_eq_prod (fun i t => (s i).indicator (gaussianPDFReal 0 1) t)]
  have hprod_nonneg : ∀ i : Fin n, 0 ≤ ∫ t, (s i).indicator (gaussianPDFReal 0 1) t := fun i =>
    integral_nonneg fun t => Set.indicator_nonneg (fun u _ => gaussianPDFReal_nonneg 0 1 u) _
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hprod_nonneg i]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hf_int i)
      (ae_of_all _ fun t => Set.indicator_nonneg (fun u _ => gaussianPDFReal_nonneg 0 1 u) _),
    gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s i <;> simp [hx, gaussianPDF]

private lemma stdGaussian_eq_withDensity (n : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) =
      volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal ((√(2 * π))⁻¹ ^ n * Real.exp (- ‖x‖ ^ 2 / 2))) := by
  rw [← map_pi_eq_stdGaussian, pi_gaussianReal_eq_withDensity]
  let e : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  change (volume.withDensity _).map e = volume.withDensity _
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  have h_eq : ∀ x : Fin n → ℝ,
      ENNReal.ofReal ((√(2 * π))⁻¹ ^ n * Real.exp (- (∑ i : Fin n, x i ^ 2) / 2)) =
      ENNReal.ofReal ((√(2 * π))⁻¹ ^ n * Real.exp (- ‖e x‖ ^ 2 / 2)) := fun x => by
    congr 3
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  simp_rw [h_eq]
  rw [← lintegral_indicator (e.measurable hs)]
  have hind_comp : (fun x : Fin n → ℝ => (e ⁻¹' s).indicator
      (fun y : Fin n → ℝ => ENNReal.ofReal ((√(2 * π))⁻¹ ^ n * Real.exp (- ‖e y‖ ^ 2 / 2))) x) =
      fun x => s.indicator
        (fun y : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal ((√(2 * π))⁻¹ ^ n * Real.exp (- ‖y‖ ^ 2 / 2))) (e x) := by
    ext x
    by_cases hx : e x ∈ s <;> simp [hx]
  have hmeas_ind : Measurable (s.indicator (fun y : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal ((√(2 * π))⁻¹ ^ n * Real.exp (- ‖y‖ ^ 2 / 2)))) :=
    Measurable.indicator (by fun_prop) hs
  rw [hind_comp, ← lintegral_map hmeas_ind e.measurable, hmp.map_eq, lintegral_indicator hs]

private noncomputable def unitVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private lemma stdGaussian_cone_eq_sphereUniformMeasure {n : ℕ} (hn : 0 < n)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hS : MeasurableSet S) :
    (stdGaussian (EuclideanSpace ℝ (Fin n)))
      {x : EuclideanSpace ℝ (Fin n) | ∃ hx : x ≠ 0, unitVec x hx ∈ S} =
      OMA.S_mo_283824.sphereUniformMeasure n S := by
  let E := EuclideanSpace ℝ (Fin n)
  have : NeZero n := ⟨hn.ne'⟩
  have h_nontriv : Nontrivial E := inferInstance
  let ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((√(2 * π))⁻¹ ^ n * Real.exp (- r ^ 2 / 2))
  have hρ_meas : Measurable ρ := by fun_prop
  have h_cone : ∀ (T : Set (Metric.sphere (0 : E) 1)),
      MeasurableSet T →
      (stdGaussian E) {x : E | ∃ hx : x ≠ 0, unitVec x hx ∈ T} =
      (volume : Measure E).toSphere T *
        ∫⁻ r : Set.Ioi (0 : ℝ), ρ r.1 ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) :=
    fun T hT => by
      let A_T : Set E := {x : E | ∃ hx : x ≠ 0, unitVec x hx ∈ T}
      let B_T : Set ({0}ᶜ : Set E) := (homeomorphUnitSphereProd E) ⁻¹' (T ×ˢ Set.univ)
      have hA_eq : A_T = Subtype.val '' B_T := by
        ext x
        simp only [A_T, B_T, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Set.mem_prod,
          Set.mem_univ, and_true, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff,
          exists_and_right, exists_eq_right]
        constructor
        · rintro ⟨hx, hmem⟩
          exact ⟨hx, by simpa [unitVec, homeomorphUnitSphereProd, homeomorphSphereProd] using hmem⟩
        · rintro ⟨hx, hmem⟩
          exact ⟨hx, by simpa [unitVec, homeomorphUnitSphereProd, homeomorphSphereProd] using hmem⟩
      have hB_meas : MeasurableSet B_T :=
        (hT.prod MeasurableSet.univ).preimage (homeomorphUnitSphereProd E).continuous.measurable
      have hA_meas : MeasurableSet A_T := by
        rw [hA_eq]
        exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr hB_meas
      have h_sub_comap : ∫⁻ x in A_T, ρ ‖x‖ ∂volume =
          ∫⁻ y : ({0}ᶜ : Set E), B_T.indicator (fun z : ({0}ᶜ : Set E) => ρ ‖z.1‖) y ∂(volume.comap Subtype.val) := by
        conv_lhs =>
          rw [← lintegral_indicator hA_meas,
            ← restrict_compl_singleton (μ := (volume : Measure E)) (0 : E),
            ← lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl
              (fun x => A_T.indicator (fun z => ρ ‖z‖) x)]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ B_T
        · have hyA : y.1 ∈ A_T := hA_eq ▸ ⟨y, hy, rfl⟩
          simp [hy, hyA]
        · have hyA : y.1 ∉ A_T := by
            intro hmem
            rw [hA_eq] at hmem
            rcases hmem with ⟨z, hzB, hzeq⟩
            exact hy ((Subtype.ext hzeq) ▸ hzB)
          simp [hy, hyA]
      have h_sphere_prod :
          ∫⁻ y : ({0}ᶜ : Set E), B_T.indicator (fun z : ({0}ᶜ : Set E) => ρ ‖z.1‖) y ∂(volume.comap Subtype.val) =
          ∫⁻ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ),
            (T ×ˢ Set.univ).indicator (fun q => ρ q.2.1) p
              ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
        have h_eq_fn : (fun y : ({0}ᶜ : Set E) => B_T.indicator (fun z : ({0}ᶜ : Set E) => ρ ‖z.1‖) y) =
            (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
              (T ×ˢ Set.univ).indicator (fun q => ρ q.2.1) p) ∘ (homeomorphUnitSphereProd E) := by
          ext y
          by_cases hy : y ∈ B_T
          · have hy2 : (homeomorphUnitSphereProd E) y ∈ T ×ˢ Set.univ := hy
            simp [hy, hy2, homeomorphUnitSphereProd_apply_snd_coe]
          · have hy2 : (homeomorphUnitSphereProd E) y ∉ T ×ˢ Set.univ := hy
            simp [hy, hy2]
        rw [h_eq_fn]
        exact (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E)).lintegral_comp_emb
          (Homeomorph.measurableEmbedding _) _
      have h_tonelli :
          ∫⁻ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ),
            (T ×ˢ Set.univ).indicator (fun q => ρ q.2.1) p
              ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) =
          (volume : Measure E).toSphere T *
            ∫⁻ r : Set.Ioi (0 : ℝ), ρ r.1 ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
        rw [lintegral_prod]
        · have h_inner : ∀ x : Metric.sphere (0 : E) 1,
              (∫⁻ r : Set.Ioi (0 : ℝ), (T ×ˢ Set.univ).indicator (fun q => ρ q.2.1) (x, r)
                ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))) =
              T.indicator (fun _ =>
                ∫⁻ r : Set.Ioi (0 : ℝ), ρ r.1 ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))) x :=
            fun x => by
              by_cases hx : x ∈ T
              · simp [hx]
              · simp [hx]
          simp_rw [h_inner]
          rw [lintegral_indicator hT, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
            Set.univ_inter, mul_comm]
        · exact ((hρ_meas.comp (measurable_subtype_coe.comp measurable_snd)).indicator
            (hT.prod MeasurableSet.univ)).aemeasurable
      rw [show {x : E | ∃ hx : x ≠ 0, unitVec x hx ∈ T} = A_T from rfl,
        stdGaussian_eq_withDensity n, withDensity_apply _ hA_meas, h_sub_comap, h_sphere_prod, h_tonelli]
  let C : ℝ≥0∞ := ∫⁻ r : Set.Ioi (0 : ℝ), ρ r.1 ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))
  have h1_eq : 1 = (volume : Measure E).toSphere Set.univ * C := by
    have huniv := h_cone Set.univ MeasurableSet.univ
    have h_ae_ne : (stdGaussian E) {x : E | ∃ hx : x ≠ 0, unitVec x hx ∈ Set.univ} = 1 := by
      have h_eq_compl : {x : E | ∃ hx : x ≠ 0, unitVec x hx ∈ Set.univ} = ({0}ᶜ : Set E) := by
        ext x
        simp
      rw [h_eq_compl]
      have h0 : (stdGaussian E) {0} = 0 := by
        rw [stdGaussian_eq_withDensity n]
        exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), h0, measure_univ, tsub_zero]
    rw [h_ae_ne] at huniv
    exact huniv
  have hs_ne0 : (volume : Measure E).toSphere Set.univ ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1_eq
    exact one_ne_zero h1_eq
  have hs_ne_top : (volume : Measure E).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  have hC : C = ((volume : Measure E).toSphere Set.univ)⁻¹ := by
    have hmul := congrArg (((volume : Measure E).toSphere Set.univ)⁻¹ * ·) h1_eq
    rw [mul_one, ← mul_assoc, ENNReal.inv_mul_cancel hs_ne0 hs_ne_top, one_mul] at hmul
    exact hmul.symm
  rw [h_cone S hS]
  change (volume : Measure E).toSphere S * C = _
  rw [hC, mul_comm, OMA.S_mo_283824.sphereUniformMeasure, Measure.smul_apply, smul_eq_mul]

private lemma chernoff_tail_bound {n : ℕ} (hn : 0 < n) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hk0 : 0 < Module.finrank ℝ V) (hkn : Module.finrank ℝ V < n)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x : EuclideanSpace ℝ (Fin n) |
        (q ^ 2 - (Module.finrank ℝ V : ℝ) / n) *
          ((1 - q ^ 2) * ‖V.orthogonalProjectionOnto x‖ ^ 2 -
            q ^ 2 * (‖x‖ ^ 2 - ‖V.orthogonalProjectionOnto x‖ ^ 2)) ≥ 0} ≤
      Real.exp (- (n : ℝ) * (q - √((Module.finrank ℝ V : ℝ) / n)) ^ 2 / 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let k := Module.finrank ℝ V
  have hk_orth : Module.finrank ℝ Vᗮ = n - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  let b₁ : OrthonormalBasis (Fin k) ℝ V := stdOrthonormalBasis ℝ V
  let b₂ : OrthonormalBasis (Fin (n - k)) ℝ Vᗮ :=
    (stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr hk_orth)
  let f : Fin k ⊕ Fin (n - k) → E := Sum.elim (fun i => (b₁ i : E)) (fun j => (b₂ j : E))
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    rintro (i₁ | j₁) (i₂ | j₂)
    · simp only [f, Sum.elim_inl, Sum.inl.injEq]
      exact (orthonormal_iff_ite.mp b₁.orthonormal) i₁ i₂
    · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (b₁ i₁).2 (b₂ j₂).2
    · simp only [f, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (b₁ i₂).2 (b₂ j₁).2
    · simp only [f, Sum.elim_inr, Sum.inr.injEq]
      exact (orthonormal_iff_ite.mp b₂.orthonormal) j₁ j₂
  let b : OrthonormalBasis (Fin k ⊕ Fin (n - k)) ℝ E :=
    OrthonormalBasis.mk hf_orth (le_of_eq (hf_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin]
      omega)).symm)
  have hb_inl : ∀ i : Fin k, b (Sum.inl i) = (b₁ i : E) := fun i => by
    simp [b, OrthonormalBasis.coe_mk, f]
  have hb_inr : ∀ j : Fin (n - k), b (Sum.inr j) = (b₂ j : E) := fun j => by
    simp [b, OrthonormalBasis.coe_mk, f]
  have hproj_norm_sq : ∀ x : E,
      ‖V.orthogonalProjectionOnto x‖ ^ 2 = ∑ i : Fin k, ⟪b (Sum.inl i), x⟫ ^ 2 := fun x => by
    have hx_decomp := b.sum_repr' x
    let xV : E := ∑ i : Fin k, ⟪b (Sum.inl i), x⟫ • b (Sum.inl i)
    let xVp : E := ∑ j : Fin (n - k), ⟪b (Sum.inr j), x⟫ • b (Sum.inr j)
    have hxV_mem : xV ∈ V := Submodule.sum_mem V fun i _ =>
      V.smul_mem _ (hb_inl i ▸ (b₁ i).2)
    have hxVp_mem : xVp ∈ Vᗮ := Submodule.sum_mem Vᗮ fun j _ =>
      Vᗮ.smul_mem _ (hb_inr j ▸ (b₂ j).2)
    have hx_eq : x = xV + xVp := by
      calc x = ∑ p : Fin k ⊕ Fin (n - k), ⟪b p, x⟫ • b p := hx_decomp.symm
        _ = xV + xVp := Fintype.sum_sum_type _
    have hP : (V.orthogonalProjectionOnto x : E) = xV := by
      rw [hx_eq, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨xV, hxV_mem⟩,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hxVp_mem]
      simp
    change ‖(V.orthogonalProjectionOnto x : E)‖ ^ 2 = _
    rw [hP]
    have hxV_eq : xV = ∑ i : Fin k, ⟪b (Sum.inl i), x⟫ • b (Sum.inl i) := rfl
    calc ‖xV‖ ^ 2 = ⟪xV, xV⟫ := (real_inner_self_eq_norm_sq xV).symm
      _ = ∑ i : Fin k, ∑ j : Fin k,
            ⟪b (Sum.inl i), x⟫ * ⟪b (Sum.inl j), x⟫ * ⟪b (Sum.inl i), b (Sum.inl j)⟫ := by
          change ⟪∑ i : Fin k, ⟪b (Sum.inl i), x⟫ • b (Sum.inl i),
            ∑ j : Fin k, ⟪b (Sum.inl j), x⟫ • b (Sum.inl j)⟫ = _
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_left, real_inner_smul_right]
          ring
      _ = ∑ i : Fin k, ⟪b (Sum.inl i), x⟫ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have horth : ∀ j : Fin k, ⟪b (Sum.inl i), b (Sum.inl j)⟫ = if i = j then 1 else 0 :=
            fun j => by
              have h := (orthonormal_iff_ite.mp b.orthonormal) (Sum.inl i) (Sum.inl j)
              simpa only [Sum.inl.injEq] using h
          simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte, sq]
  have hnorm_sq : ∀ x : E,
      ‖x‖ ^ 2 - ‖V.orthogonalProjectionOnto x‖ ^ 2 = ∑ j : Fin (n - k), ⟪b (Sum.inr j), x⟫ ^ 2 :=
    fun x => by
      have htot := b.sum_sq_inner_right x
      rw [Fintype.sum_sum_type, ← hproj_norm_sq x] at htot
      linarith
  let c : ℝ := q ^ 2
  let p : ℝ := (k : ℝ) / n
  let t : ℝ := (c - p) / (2 * c * (1 - c))
  have hc0 : 0 < c := by dsimp only [c]; positivity
  have hc1 : c < 1 := by dsimp only [c]; nlinarith
  have hp0 : 0 < p := by dsimp only [p]; positivity
  have hp1 : p < 1 := by
    dsimp only [p]
    rw [div_lt_one (by exact_mod_cast hn)]
    exact_mod_cast hkn
  have ha1 : t * (1 - c) < 1 / 2 := by
    have h_eq : t * (1 - c) = 1 / 2 - p / (2 * c) := by
      dsimp only [t]
      have h1c : 1 - c ≠ 0 := by linarith
      field_simp
    rw [h_eq]
    have : 0 < p / (2 * c) := by positivity
    linarith
  have ha2 : -t * c < 1 / 2 := by
    have h_eq : -t * c = 1 / 2 - (1 - p) / (2 * (1 - c)) := by
      dsimp only [t]
      have h1c : 1 - c ≠ 0 := by linarith
      field_simp
      ring
    rw [h_eq]
    have : 0 < (1 - p) / (2 * (1 - c)) := div_pos (by linarith) (by linarith)
    linarith
  let coordMap : (Fin k ⊕ Fin (n - k) → ℝ) → E := fun coord => ∑ m, coord m • b m
  let h : Fin k ⊕ Fin (n - k) → ℝ → ℝ := Sum.elim
    (fun _ y => Real.exp (t * (1 - c) * y ^ 2))
    (fun _ y => Real.exp (-t * c * y ^ 2))
  let g : E → ℝ := fun x =>
    Real.exp (t * ((1 - c) * ‖V.orthogonalProjectionOnto x‖ ^ 2 -
      c * (‖x‖ ^ 2 - ‖V.orthogonalProjectionOnto x‖ ^ 2)))
  have h_comp : (fun coord => g (coordMap coord)) =
      fun coord => ∏ m : Fin k ⊕ Fin (n - k), h m (coord m) := by
    ext coord
    have h_inner_inl : ∀ i : Fin k, ⟪b (Sum.inl i), coordMap coord⟫ = coord (Sum.inl i) := fun i => by
      dsimp only [coordMap]
      rw [inner_sum]
      have horth : ∀ m, ⟪b (Sum.inl i), coord m • b m⟫ =
          if m = Sum.inl i then coord (Sum.inl i) else 0 := fun m => by
        rw [real_inner_smul_right]
        have hm := (orthonormal_iff_ite.mp b.orthonormal) (Sum.inl i) m
        split_ifs with hmeq
        · subst hmeq; rw [hm, if_pos rfl, mul_one]
        · rw [hm, if_neg (Ne.symm hmeq), mul_zero]
      simp [horth]
    have h_inner_inr : ∀ j : Fin (n - k), ⟪b (Sum.inr j), coordMap coord⟫ = coord (Sum.inr j) :=
      fun j => by
        dsimp only [coordMap]
        rw [inner_sum]
        have horth : ∀ m, ⟪b (Sum.inr j), coord m • b m⟫ =
            if m = Sum.inr j then coord (Sum.inr j) else 0 := fun m => by
          rw [real_inner_smul_right]
          have hm := (orthonormal_iff_ite.mp b.orthonormal) (Sum.inr j) m
          split_ifs with hmeq
          · subst hmeq; rw [hm, if_pos rfl, mul_one]
          · rw [hm, if_neg (Ne.symm hmeq), mul_zero]
        simp [horth]
    dsimp only [g]
    rw [hnorm_sq, hproj_norm_sq]
    simp_rw [h_inner_inl, h_inner_inr]
    rw [Fintype.prod_sum_type]
    simp only [h, Sum.elim_inl, Sum.elim_inr, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [mul_sub, sub_eq_add_neg, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => by ring
  have h_pi_int : Integrable (fun coord => g (coordMap coord))
      (Measure.pi fun _ : Fin k ⊕ Fin (n - k) => gaussianReal 0 1) := by
    rw [h_comp]
    refine Integrable.fintype_prod fun m => ?_
    cases m with
    | inl _ => exact integrable_exp_mul_sq_gaussianReal ha1
    | inr _ => exact integrable_exp_mul_sq_gaussianReal ha2
  have h_coord_meas : Measurable coordMap := by fun_prop
  have hg_meas : Measurable g := by fun_prop
  have h_std_eq : stdGaussian E =
      (Measure.pi fun _ : Fin k ⊕ Fin (n - k) => gaussianReal 0 1).map coordMap :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have hg_int : Integrable g (stdGaussian E) := by
    rw [h_std_eq]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable h_coord_meas.aemeasurable).mpr h_pi_int
  have h_integral_eq : ∫ x, g x ∂(stdGaussian E) =
      (1 - 2 * (t * (1 - c))) ^ (-(k : ℝ) / 2) *
        (1 - 2 * (-t * c)) ^ (-((n - k : ℕ) : ℝ) / 2) := by
    rw [h_std_eq, integral_map h_coord_meas.aemeasurable hg_meas.aestronglyMeasurable, h_comp,
      integral_fintype_prod_eq_prod]
    rw [Fintype.prod_sum_type]
    have hL : (∏ _i : Fin k, ∫ y : ℝ, h (Sum.inl _i) y ∂(gaussianReal 0 1)) =
        (1 - 2 * (t * (1 - c))) ^ (-(k : ℝ) / 2) := by
      simp_rw [h, Sum.elim_inl, integral_exp_mul_sq_gaussianReal ha1]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith : 0 ≤ 1 - 2 * (t * (1 - c)))]
      congr 1
      ring
    have hR : (∏ _j : Fin (n - k), ∫ y : ℝ, h (Sum.inr _j) y ∂(gaussianReal 0 1)) =
        (1 - 2 * (-t * c)) ^ (-((n - k : ℕ) : ℝ) / 2) := by
      simp_rw [h, Sum.elim_inr, integral_exp_mul_sq_gaussianReal ha2]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith : 0 ≤ 1 - 2 * (-t * c))]
      congr 1
      ring
    rw [hL, hR]
  have h_base1 : 1 - 2 * (t * (1 - c)) = p / c := by
    dsimp only [t]
    have h1c : 1 - c ≠ 0 := by linarith
    field_simp
    ring
  have h_base2 : 1 - 2 * (-t * c) = (1 - p) / (1 - c) := by
    dsimp only [t]
    have h1c : 1 - c ≠ 0 := by linarith
    field_simp
    ring
  have h_bound_int : ∫ x, g x ∂(stdGaussian E) ≤ Real.exp (- (n : ℝ) * (q - √p) ^ 2 / 2) := by
    rw [h_integral_eq, h_base1, h_base2]
    have h_pc_pos : 0 < p / c := div_pos hp0 hc0
    have h_1pc_pos : 0 < (1 - p) / (1 - c) := div_pos (by linarith) (by linarith)
    rw [Real.rpow_def_of_pos h_pc_pos, Real.rpow_def_of_pos h_1pc_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h_log1 : Real.log (p / c) = -Real.log (c / p) := by
      rw [← inv_div, Real.log_inv]
    have h_log2 : Real.log ((1 - p) / (1 - c)) = -Real.log ((1 - c) / (1 - p)) := by
      rw [← inv_div, Real.log_inv]
    rw [h_log1, h_log2]
    have h_kl := kl_le_neg_sq (r := √p) (q := q) (Real.sqrt_pos.mpr hp0)
      (by rw [Real.sqrt_lt' one_pos]; simpa using hp1) hq0 hq1
    rw [Real.sq_sqrt hp0.le] at h_kl
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h_nk : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - p) := by
      rw [Nat.cast_sub (by exact hkn.le : k ≤ n)]
      dsimp only [p]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    have hk_eq : (k : ℝ) = (n : ℝ) * p := by
      dsimp only [p]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    have h_sum_eq : -Real.log (c / p) * (-(k : ℝ) / 2) +
        -Real.log ((1 - c) / (1 - p)) * (-((n - k : ℕ) : ℝ) / 2) =
        ((n : ℝ) / 2) * (p * Real.log (c / p) + (1 - p) * Real.log ((1 - c) / (1 - p))) := by
      rw [hk_eq, h_nk]
      ring
    rw [h_sum_eq]
    calc ((n : ℝ) / 2) * (p * Real.log (c / p) + (1 - p) * Real.log ((1 - c) / (1 - p)))
      _ ≤ ((n : ℝ) / 2) * (-(q - √p) ^ 2) := by
          gcongr
      _ = -(n : ℝ) * (q - √p) ^ 2 / 2 := by ring
  have h_markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => Real.exp_pos _ |>.le)
    hg_int 1
  rw [one_mul] at h_markov
  have h_sub : {x : E | (c - p) * ((1 - c) * ‖V.orthogonalProjectionOnto x‖ ^ 2 -
      c * (‖x‖ ^ 2 - ‖V.orthogonalProjectionOnto x‖ ^ 2)) ≥ 0} ⊆ {x : E | 1 ≤ g x} := by
    intro x hx
    change 1 ≤ Real.exp _
    rw [Real.one_le_exp_iff]
    dsimp only [t]
    rw [div_mul_eq_mul_div]
    exact div_nonneg hx (by positivity)
  have h_meas_le : (stdGaussian E).real
      {x : E | (c - p) * ((1 - c) * ‖V.orthogonalProjectionOnto x‖ ^ 2 -
        c * (‖x‖ ^ 2 - ‖V.orthogonalProjectionOnto x‖ ^ 2)) ≥ 0} ≤
      (stdGaussian E).real {x : E | 1 ≤ g x} :=
    measureReal_mono h_sub
  exact (h_meas_le.trans h_markov).trans h_bound_int

end MO283824Proof

open MO283824Proof in
theorem OMA.solution : type_of% @OMA.S_mo_283824.main := by
  intro n hn V ε hε
  let E := EuclideanSpace ℝ (Fin n)
  let k := Module.finrank ℝ V
  have : NeZero n := ⟨hn.ne'⟩
  have h_nontriv : Nontrivial E := inferInstance
  let μ := OMA.S_mo_283824.sphereUniformMeasure n
  have h_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ, OMA.S_mo_283824.sphereUniformMeasure]
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel
      (mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero (μ := (volume : Measure E))))
      (measure_ne_top _ _)
  have h_univ_real : μ.real Set.univ = 1 := by simp [measureReal_def]
  have h_exp_pos : 0 < Real.exp (- (n : ℝ) * ε ^ 2 / 2) := Real.exp_pos _
  by_cases hk0 : k = 0
  · have hV_bot : V = ⊥ := Submodule.finrank_eq_zero.mp hk0
    have h_all : {x : Metric.sphere (0 : E) 1 |
        |‖V.orthogonalProjectionOnto x.1‖ - √((Module.finrank ℝ V : ℝ) / n)| ≤ ε} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hx_mem : (V.orthogonalProjectionOnto x.1 : E) ∈ (⊥ : Submodule ℝ E) :=
        hV_bot ▸ (V.orthogonalProjectionOnto x.1).2
      have hx0 : (V.orthogonalProjectionOnto x.1 : E) = 0 := by simpa using hx_mem
      have h_norm0 : ‖V.orthogonalProjectionOnto x.1‖ = 0 := by
        change ‖(V.orthogonalProjectionOnto x.1 : E)‖ = 0
        rw [hx0, norm_zero]
      rw [h_norm0, show (Module.finrank ℝ V : ℝ) = 0 by exact_mod_cast hk0]
      simp [hε]
    change 1 - 2 * Real.exp (- (n : ℝ) * ε ^ 2 / 2) ≤ μ.real _
    rw [h_all, h_univ_real]
    linarith
  by_cases hkn : k = n
  · have hk_eq_dim : k = Module.finrank ℝ E := by
      rw [hkn, finrank_euclideanSpace_fin]
    have hV_top : V = ⊤ := Submodule.eq_top_of_finrank_eq hk_eq_dim
    have h_all : {x : Metric.sphere (0 : E) 1 |
        |‖V.orthogonalProjectionOnto x.1‖ - √((Module.finrank ℝ V : ℝ) / n)| ≤ ε} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hx_mem : x.1 ∈ V := hV_top ▸ trivial
      have h_norm1 : ‖V.orthogonalProjectionOnto x.1‖ = ‖x.1‖ := by
        change ‖(V.orthogonalProjectionOnto x.1 : E)‖ = ‖x.1‖
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x.1, hx_mem⟩]
      have hx_norm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      have hkn_div : (Module.finrank ℝ V : ℝ) / n = 1 := by
        change (k : ℝ) / n = 1
        rw [hkn, div_self (by exact_mod_cast hn.ne')]
      rw [h_norm1, hx_norm, hkn_div, Real.sqrt_one, sub_self, abs_zero]
      exact hε
    change 1 - 2 * Real.exp (- (n : ℝ) * ε ^ 2 / 2) ≤ μ.real _
    rw [h_all, h_univ_real]
    linarith
  have hk_lt_n : k < n := by
    have hle : k ≤ n := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le V
    omega
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  let r := √((k : ℝ) / n)
  let S : Set (Metric.sphere (0 : E) 1) :=
    {x : Metric.sphere (0 : E) 1 | |‖V.orthogonalProjectionOnto x.1‖ - r| ≤ ε}
  let S_up : Set (Metric.sphere (0 : E) 1) :=
    {x : Metric.sphere (0 : E) 1 | r + ε < ‖V.orthogonalProjectionOnto x.1‖}
  let S_lo : Set (Metric.sphere (0 : E) 1) :=
    {x : Metric.sphere (0 : E) 1 | ‖V.orthogonalProjectionOnto x.1‖ < r - ε}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le (by fun_prop) measurable_const
  have hSup_meas : MeasurableSet S_up := by
    refine measurableSet_lt measurable_const (by fun_prop)
  have hSlo_meas : MeasurableSet S_lo := by
    refine measurableSet_lt (by fun_prop) measurable_const
  have h_compl_sub : Sᶜ ⊆ S_up ∪ S_lo := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, S, S_up, S_lo] at hx ⊢
    rcases lt_abs.mp hx with h | h
    · left; change r + ε < _; linarith
    · right; change _ < r - ε; linarith
  have h_up_bound : μ.real S_up ≤ Real.exp (- (n : ℝ) * ε ^ 2 / 2) := by
    by_cases hq : 1 ≤ r + ε
    · have h_empty : S_up = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        have h1 : ‖V.orthogonalProjectionOnto x.1‖ ≤ ‖x.1‖ :=
          Submodule.norm_orthogonalProjectionOnto_apply_le V x.1
        have h2 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
        change r + ε < ‖V.orthogonalProjectionOnto x.1‖ at hx
        linarith
      rw [h_empty, measureReal_empty]
      exact h_exp_pos.le
    · push Not at hq
      have hq0 : 0 < r + ε := by
        have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hk_pos) (by exact_mod_cast hn))
        linarith
      let S_up' : Set (Metric.sphere (0 : E) 1) :=
        {x : Metric.sphere (0 : E) 1 | r + ε ≤ ‖V.orthogonalProjectionOnto x.1‖}
      have hSup'_meas : MeasurableSet S_up' := measurableSet_le measurable_const (by fun_prop)
      have h_mono : μ.real S_up ≤ μ.real S_up' :=
        measureReal_mono fun x hx => by
          change r + ε < ‖V.orthogonalProjectionOnto x.1‖ at hx
          exact hx.le
      have h_cone_eq := stdGaussian_cone_eq_sphereUniformMeasure hn hSup'_meas
      have h_cone_real : μ.real S_up' = (stdGaussian E).real
          {x : E | ∃ hx : x ≠ 0, unitVec x hx ∈ S_up'} := by
        rw [Measure.real, Measure.real, h_cone_eq]
      have h_sub_chern : {x : E | ∃ hx : x ≠ 0, unitVec x hx ∈ S_up'} ⊆
          {x : E |
            ((r + ε) ^ 2 - (k : ℝ) / n) *
              ((1 - (r + ε) ^ 2) * ‖V.orthogonalProjectionOnto x‖ ^ 2 -
                (r + ε) ^ 2 * (‖x‖ ^ 2 - ‖V.orthogonalProjectionOnto x‖ ^ 2)) ≥ 0} := by
        intro x ⟨hx, hxmem⟩
        change r + ε ≤ ‖V.orthogonalProjectionOnto (‖x‖⁻¹ • x)‖ at hxmem
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] at hxmem
        have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hx_le : (r + ε) * ‖x‖ ≤ ‖V.orthogonalProjectionOnto x‖ := by
          rw [le_inv_mul_iff₀ hnx] at hxmem
          linarith
        have hx_sq : (r + ε) ^ 2 * ‖x‖ ^ 2 ≤ ‖V.orthogonalProjectionOnto x‖ ^ 2 := by
          have hsq : ((r + ε) * ‖x‖) ^ 2 ≤ ‖V.orthogonalProjectionOnto x‖ ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hq0.le hnx.le) hx_le 2
          linarith [show ((r + ε) * ‖x‖) ^ 2 = (r + ε) ^ 2 * ‖x‖ ^ 2 by ring]
        have h_diff_nonneg : 0 ≤ (1 - (r + ε) ^ 2) * ‖V.orthogonalProjectionOnto x‖ ^ 2 -
            (r + ε) ^ 2 * (‖x‖ ^ 2 - ‖V.orthogonalProjectionOnto x‖ ^ 2) := by
          linarith
        have h_cp_nonneg : 0 ≤ (r + ε) ^ 2 - (k : ℝ) / n := by
          have hr2 : r ^ 2 = (k : ℝ) / n := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))
          have hr0 : 0 ≤ r := Real.sqrt_nonneg _
          nlinarith
        exact mul_nonneg h_cp_nonneg h_diff_nonneg
      have h_chern := chernoff_tail_bound hn V hk_pos hk_lt_n hq0 hq
      have h_eps_eq : r + ε - r = ε := by ring
      change (stdGaussian E).real _ ≤ Real.exp (- (n : ℝ) * (r + ε - r) ^ 2 / 2) at h_chern
      rw [h_eps_eq] at h_chern
      exact h_mono.trans (h_cone_real.trans_le ((measureReal_mono h_sub_chern).trans h_chern))
  have h_lo_bound : μ.real S_lo ≤ Real.exp (- (n : ℝ) * ε ^ 2 / 2) := by
    by_cases hq : r - ε ≤ 0
    · have h_empty : S_lo = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        have h1 : 0 ≤ ‖V.orthogonalProjectionOnto x.1‖ := norm_nonneg _
        change ‖V.orthogonalProjectionOnto x.1‖ < r - ε at hx
        linarith
      rw [h_empty, measureReal_empty]
      exact h_exp_pos.le
    · push Not at hq
      have hq1 : r - ε < 1 := by
        have hr1 : r < 1 := by
          rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by exact_mod_cast hn)]
          exact_mod_cast hk_lt_n
        linarith
      let S_lo' : Set (Metric.sphere (0 : E) 1) :=
        {x : Metric.sphere (0 : E) 1 | ‖V.orthogonalProjectionOnto x.1‖ ≤ r - ε}
      have hSlo'_meas : MeasurableSet S_lo' := measurableSet_le (by fun_prop) measurable_const
      have h_mono : μ.real S_lo ≤ μ.real S_lo' :=
        measureReal_mono fun x hx => by
          change ‖V.orthogonalProjectionOnto x.1‖ < r - ε at hx
          exact hx.le
      have h_cone_eq := stdGaussian_cone_eq_sphereUniformMeasure hn hSlo'_meas
      have h_cone_real : μ.real S_lo' = (stdGaussian E).real
          {x : E | ∃ hx : x ≠ 0, unitVec x hx ∈ S_lo'} := by
        rw [Measure.real, Measure.real, h_cone_eq]
      have h_sub_chern : {x : E | ∃ hx : x ≠ 0, unitVec x hx ∈ S_lo'} ⊆
          {x : E |
            ((r - ε) ^ 2 - (k : ℝ) / n) *
              ((1 - (r - ε) ^ 2) * ‖V.orthogonalProjectionOnto x‖ ^ 2 -
                (r - ε) ^ 2 * (‖x‖ ^ 2 - ‖V.orthogonalProjectionOnto x‖ ^ 2)) ≥ 0} := by
        intro x ⟨hx, hxmem⟩
        change ‖V.orthogonalProjectionOnto (‖x‖⁻¹ • x)‖ ≤ r - ε at hxmem
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] at hxmem
        have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hx_le : ‖V.orthogonalProjectionOnto x‖ ≤ (r - ε) * ‖x‖ := by
          rw [inv_mul_le_iff₀ hnx] at hxmem
          linarith
        have hx_sq : ‖V.orthogonalProjectionOnto x‖ ^ 2 ≤ (r - ε) ^ 2 * ‖x‖ ^ 2 := by
          have hsq : ‖V.orthogonalProjectionOnto x‖ ^ 2 ≤ ((r - ε) * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hx_le 2
          linarith [show ((r - ε) * ‖x‖) ^ 2 = (r - ε) ^ 2 * ‖x‖ ^ 2 by ring]
        have h_diff_nonpos : (1 - (r - ε) ^ 2) * ‖V.orthogonalProjectionOnto x‖ ^ 2 -
            (r - ε) ^ 2 * (‖x‖ ^ 2 - ‖V.orthogonalProjectionOnto x‖ ^ 2) ≤ 0 := by
          linarith
        have h_cp_nonpos : (r - ε) ^ 2 - (k : ℝ) / n ≤ 0 := by
          have hr2 : r ^ 2 = (k : ℝ) / n := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))
          have hr0 : 0 ≤ r := Real.sqrt_nonneg _
          nlinarith
        exact mul_nonneg_of_nonpos_of_nonpos h_cp_nonpos h_diff_nonpos
      have h_chern := chernoff_tail_bound hn V hk_pos hk_lt_n hq hq1
      have h_eps_eq : (r - ε - r) ^ 2 = ε ^ 2 := by ring
      change (stdGaussian E).real _ ≤ Real.exp (- (n : ℝ) * (r - ε - r) ^ 2 / 2) at h_chern
      rw [h_eps_eq] at h_chern
      exact h_mono.trans (h_cone_real.trans_le ((measureReal_mono h_sub_chern).trans h_chern))
  have h_compl_bound : μ.real Sᶜ ≤ 2 * Real.exp (- (n : ℝ) * ε ^ 2 / 2) := by
    calc μ.real Sᶜ ≤ μ.real (S_up ∪ S_lo) := measureReal_mono h_compl_sub
      _ ≤ μ.real S_up + μ.real S_lo := measureReal_union_le S_up S_lo
      _ ≤ Real.exp (- (n : ℝ) * ε ^ 2 / 2) + Real.exp (- (n : ℝ) * ε ^ 2 / 2) :=
          add_le_add h_up_bound h_lo_bound
      _ = 2 * Real.exp (- (n : ℝ) * ε ^ 2 / 2) := by ring
  have hc := measureReal_compl hS_meas (μ := μ)
  rw [h_univ_real] at hc
  change 1 - 2 * Real.exp (- (n : ℝ) * ε ^ 2 / 2) ≤ μ.real S
  linarith
