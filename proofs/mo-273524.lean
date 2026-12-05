import OMAStatements.S_mo_273524

namespace OMA.X_mo_273524

open OMA.S_mo_273524 MeasureTheory Set

noncomputable abbrev planeVolume : Measure ℂ := volume

noncomputable def bothVolumes : Measure (ℂ × ℂ) := planeVolume.prod planeVolume

noncomputable def nearSingularity (z : ℂ) : ℝ :=
  (Metric.ball (0 : ℂ) 1).indicator (fun u : ℂ => ‖u‖⁻¹) z

theorem gaussian_pos (c z : ℂ) : 0 < gaussian c z := Real.exp_pos _

theorem gaussian_le_one (c z : ℂ) : gaussian c z ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

theorem gaussian_integrable (c : ℂ) : Integrable (gaussian c) planeVolume := by
  have h : Integrable (gaussian 0) planeVolume := by
    have hC := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := 1)
      (by norm_num : 0 < (1 : ℂ).re) 0 (0 : ℂ)
    have hR := Complex.reCLM.integrable_comp hC
    unfold gaussian
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp] using hR
  have hP := measurePreserving_sub_right planeVolume c
  have hi := (hP.integrable_comp_emb (MeasurableEquiv.subRight c).measurableEmbedding).mpr h
  change Integrable (fun x => gaussian 0 (x - c)) planeVolume at hi
  unfold gaussian
  simpa only [gaussian, sub_zero] using hi

theorem gaussian_integral (c : ℂ) :
    (∫ z, gaussian c z ∂planeVolume) = ∫ z, gaussian 0 z ∂planeVolume := by
  simpa only [gaussian, sub_zero] using
    integral_sub_right_eq_self (μ := planeVolume) (gaussian 0) c

theorem singularity_integrable : Integrable nearSingularity planeVolume := by
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
  refine integrableOn_ball_of_norm_le_rpow (μ := planeVolume) (C := 1) (α := 1) ?_ ?_ ?_ ?_
  · norm_num [Complex.finrank_real_complex]
  · norm_num [Complex.finrank_real_complex]
  · apply ae_of_all
    intro z
    rw [one_mul, Real.rpow_neg_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · exact (measurable_norm.inv : Measurable fun z : ℂ => ‖z‖⁻¹).aestronglyMeasurable

theorem singularity_nonneg (z : ℂ) : 0 ≤ nearSingularity z := by
  unfold nearSingularity
  exact indicator_nonneg (fun _ _ => by positivity) z

noncomputable def majorant (c₁ c₂ : ℂ) (z : ℂ × ℂ) : ℝ :=
  gaussian c₁ z.1 * nearSingularity (z.2 - z.1) + gaussian c₁ z.1 * gaussian c₂ z.2

theorem majorant_nonneg (c₁ c₂ : ℂ) (z : ℂ × ℂ) : 0 ≤ majorant c₁ c₂ z :=
  add_nonneg (mul_nonneg (gaussian_pos _ _).le (singularity_nonneg _))
    (mul_nonneg (gaussian_pos _ _).le (gaussian_pos _ _).le)

theorem kernel_norm_le (c₁ c₂ : ℂ) (z : ℂ × ℂ) : ‖kernel c₁ c₂ z‖ ≤ majorant c₁ c₂ z := by
  rw [kernel, norm_smul, Real.norm_of_nonneg (mul_nonneg (gaussian_pos _ _).le (gaussian_pos _ _).le),
    norm_inv, norm_sub_rev z.1 z.2, mul_assoc]
  by_cases hz : z.2 - z.1 ∈ Metric.ball (0 : ℂ) 1
  · have h : nearSingularity (z.2 - z.1) = ‖z.2 - z.1‖⁻¹ := indicator_of_mem hz _
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (gaussian_pos _ _).le (gaussian_pos _ _).le))
    rw [← h]
    apply mul_le_mul_of_nonneg_left _ (gaussian_pos _ _).le
    rw [h]
    simpa using mul_le_mul_of_nonneg_right (gaussian_le_one c₂ z.2)
      (inv_nonneg.mpr (norm_nonneg (z.2 - z.1)))
  · have h : 1 ≤ ‖z.2 - z.1‖ := by
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (gaussian_pos _ _).le (singularity_nonneg _)))
    apply mul_le_mul_of_nonneg_left _ (gaussian_pos _ _).le
    simpa using mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ h) (gaussian_pos c₂ z.2).le

/-- Compute the integral of the majorant using a shear and translation invariance. -/
theorem majorant_integrable_and_integral (c₁ c₂ : ℂ) :
    Integrable (majorant c₁ c₂) bothVolumes ∧
    (∫ z, majorant c₁ c₂ z ∂bothVolumes) =
      (∫ z, gaussian 0 z ∂planeVolume) *
        ((∫ z, nearSingularity z ∂planeVolume) + (∫ z, gaussian 0 z ∂planeVolume)) := by
  let f : ℂ × ℂ → ℝ := fun z => gaussian c₁ z.1 * nearSingularity z.2
  let e := MeasurableEquiv.shearSubRight ℂ
  have hP : MeasurePreserving e bothVolumes bothVolumes :=
    measurePreserving_prod_sub planeVolume planeVolume
  have hf : Integrable f bothVolumes := (gaussian_integrable c₁).mul_prod singularity_integrable
  have hfe : Integrable (f ∘ e) bothVolumes :=
    (hP.integrable_comp_emb e.measurableEmbedding).mpr hf
  have hg := (gaussian_integrable c₁).mul_prod (gaussian_integrable c₂)
  constructor
  · exact hfe.add hg
  · have hchange : (∫ z, (f ∘ e) z ∂bothVolumes) = ∫ z, f z ∂bothVolumes :=
      hP.integral_comp e.measurableEmbedding f
    change (∫ z, (f ∘ e) z + gaussian c₁ z.1 * gaussian c₂ z.2 ∂bothVolumes) = _
    rw [integral_add hfe hg, hchange,
      show (∫ z, f z ∂bothVolumes) = _ from integral_prod_mul _ _,
      show (∫ z, gaussian c₁ z.1 * gaussian c₂ z.2 ∂bothVolumes) = _ from integral_prod_mul _ _,
      gaussian_integral c₁, gaussian_integral c₂, mul_add]

theorem upper_le : upperMeasure ≤ bothVolumes :=
  Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self

theorem kernel_integrable (c₁ c₂ : ℂ) : Integrable (kernel c₁ c₂) upperMeasure := by
  have h : Integrable (kernel c₁ c₂) bothVolumes := by
    apply (majorant_integrable_and_integral c₁ c₂).1.mono'
    · unfold kernel gaussian
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · exact ae_of_all _ (kernel_norm_le c₁ c₂)
  exact h.mono_measure upper_le

theorem uniform_bound (c₁ c₂ : ℂ) :
    ‖∫ z, kernel c₁ c₂ z ∂upperMeasure‖ ≤
      (∫ z, gaussian 0 z ∂planeVolume) *
        ((∫ z, nearSingularity z ∂planeVolume) + (∫ z, gaussian 0 z ∂planeVolume)) := by
  obtain ⟨hint, hformula⟩ := majorant_integrable_and_integral c₁ c₂
  calc
    _ ≤ ∫ z, ‖kernel c₁ c₂ z‖ ∂upperMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ z, majorant c₁ c₂ z ∂upperMeasure :=
      integral_mono (kernel_integrable c₁ c₂).norm (hint.mono_measure upper_le) (kernel_norm_le c₁ c₂)
    _ ≤ ∫ z, majorant c₁ c₂ z ∂bothVolumes :=
      integral_mono_measure upper_le (ae_of_all _ (majorant_nonneg c₁ c₂)) hint
    _ = _ := hformula

/-- The real part of the symmetrized kernel for the two selected centres. -/
theorem symmetrized_formula (z : ℂ × ℂ) :
    (kernel (1 + Complex.I) Complex.I z + kernel (1 + Complex.I) Complex.I z.swap).re =
      ((Real.exp (2 * (z.1.re - z.2.re)) - 1) *
        (gaussian (1 + Complex.I) z.2 * gaussian Complex.I z.1)) *
          ((z.1.re - z.2.re) / Complex.normSq (z.1 - z.2)) := by
  have hweight :
      gaussian (1 + Complex.I) z.1 * gaussian Complex.I z.2 =
        Real.exp (2 * (z.1.re - z.2.re)) *
          (gaussian (1 + Complex.I) z.2 * gaussian Complex.I z.1) := by
    simp only [gaussian, ← Real.exp_add, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
    congr 1
    ring
  simp only [kernel, Prod.fst_swap, Prod.snd_swap, ← neg_sub z.1 z.2, inv_neg,
    Complex.add_re, Complex.neg_re, Complex.smul_re, smul_eq_mul, hweight, Complex.inv_re,
    Complex.sub_re]
  ring

theorem symmetrized_nonneg (z : ℂ × ℂ) :
    0 ≤ (kernel (1 + Complex.I) Complex.I z + kernel (1 + Complex.I) Complex.I z.swap).re := by
  have hd : 0 ≤ Complex.normSq (z.1 - z.2) := Complex.normSq_nonneg _
  rw [symmetrized_formula]
  rcases le_total 0 (z.1.re - z.2.re) with h | h
  · exact mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith)))
        (mul_nonneg (gaussian_pos _ _).le (gaussian_pos _ _).le)) (div_nonneg h hd)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))
        (mul_nonneg (gaussian_pos _ _).le (gaussian_pos _ _).le))
      (div_nonpos_of_nonpos_of_nonneg h hd)

theorem nonzero_integral :
    (∫ z, kernel (1 + Complex.I) Complex.I z ∂upperMeasure) ≠ 0 := by
  let f := kernel (1 + Complex.I) Complex.I
  let g : ℂ × ℂ → ℝ := fun z => (f z + f z.swap).re
  have hf : Integrable f upperMeasure := kernel_integrable _ _
  have hswap : Integrable (f ∘ Prod.swap) upperMeasure := hf.swap
  have hg : Integrable g upperMeasure :=
    Complex.reCLM.integrable_comp (hf.add hswap)
  have hpos : 0 < ∫ z, g z ∂upperMeasure := by
    apply (integral_pos_iff_support_of_nonneg symmetrized_nonneg hg).mpr
    let U : Set ℂ := {z | 0 < z.im}
    let A : Set ℂ := {z | 0 < z.im ∧ 1 < z.re}
    let B : Set ℂ := {z | 0 < z.im ∧ z.re < 0}
    have hA : IsOpen A := (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_const Complex.continuous_re)
    have hB : IsOpen B := (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_re continuous_const)
    have hAne : A.Nonempty := ⟨⟨2, 1⟩, by norm_num [A]⟩
    have hBne : B.Nonempty := ⟨⟨-1, 1⟩, by norm_num [B]⟩
    have hAU : A ⊆ U := fun _ hz => hz.1
    have hBU : B ⊆ U := fun _ hz => hz.1
    have hprod : 0 < upperMeasure (A ×ˢ B) := by
      change 0 < ((planeVolume.restrict U).prod (planeVolume.restrict U)) (A ×ˢ B)
      rw [Measure.prod_prod, Measure.restrict_apply hA.measurableSet,
        Measure.restrict_apply hB.measurableSet, inter_eq_left.mpr hAU, inter_eq_left.mpr hBU]
      exact ENNReal.mul_pos_iff.mpr ⟨hA.measure_pos planeVolume hAne, hB.measure_pos planeVolume hBne⟩
    refine hprod.trans_le (measure_mono fun z hz => ?_)
    have hzre : z.2.re < z.1.re := by linarith [hz.1.2, hz.2.2]
    have hden : 0 < Complex.normSq (z.1 - z.2) := by
      apply Complex.normSq_pos.mpr
      intro h
      have := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.zero_re] at this
      linarith
    apply ne_of_gt
    change 0 < (kernel (1 + Complex.I) Complex.I z + kernel (1 + Complex.I) Complex.I z.swap).re
    rw [symmetrized_formula]
    have hE : 1 < Real.exp (2 * (z.1.re - z.2.re)) :=
      Real.one_lt_exp_iff.mpr (by linarith)
    exact mul_pos (mul_pos (sub_pos.mpr hE) (mul_pos (gaussian_pos (1 + Complex.I) z.2)
      (gaussian_pos Complex.I z.1))) (div_pos (sub_pos.mpr hzre) hden)
  intro hn
  have hswap' : (∫ z, (f ∘ Prod.swap) z ∂upperMeasure) = ∫ z, f z ∂upperMeasure :=
    integral_prod_swap f
  change 0 < ∫ z, Complex.reCLM ((f + f ∘ Prod.swap) z) ∂upperMeasure at hpos
  rw [Complex.reCLM.integral_comp_comm (hf.add hswap)] at hpos
  simp only [Pi.add_apply] at hpos
  rw [integral_add hf hswap, hswap'] at hpos
  change (∫ z, f z ∂upperMeasure) = 0 at hn
  simp [hn] at hpos

end OMA.X_mo_273524

open OMA.S_mo_273524 OMA.X_mo_273524 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273524.main) := by
  rintro ⟨c, hc⟩
  have hne : c ≠ 0 := by
    intro hzero
    apply nonzero_integral
    have hcentres : 1 + Complex.I ≠ Complex.I := by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre
    rw [(hc (1 + Complex.I) Complex.I (by norm_num) (by norm_num) hcentres).2, hzero, zero_div]
  let M := (∫ z, gaussian 0 z ∂planeVolume) *
    ((∫ z, nearSingularity z ∂planeVolume) + (∫ z, gaussian 0 z ∂planeVolume))
  have hM : 0 ≤ M := mul_nonneg (integral_nonneg fun _ => (gaussian_pos _ _).le)
    (add_nonneg (integral_nonneg singularity_nonneg) (integral_nonneg fun _ => (gaussian_pos _ _).le))
  let t : ℝ := ‖c‖ / (M + 1)
  have ht : 0 < t := div_pos (norm_pos_iff.mpr hne) (by linarith)
  have hdiff : (t : ℂ) + Complex.I - Complex.I = t := add_sub_cancel_right _ _
  have hcentres : (t : ℂ) + Complex.I ≠ Complex.I := by
    apply sub_ne_zero.mp
    rw [hdiff]
    exact_mod_cast ht.ne'
  have hI := (hc ((t : ℂ) + Complex.I) Complex.I (by simp) (by simp) hcentres).2
  have hbound := uniform_bound ((t : ℂ) + Complex.I) Complex.I
  rw [hI, hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le] at hbound
  change ‖c‖ / t ≤ M at hbound
  have heq : ‖c‖ / t = M + 1 := by
    dsimp [t]
    field_simp [norm_ne_zero_iff.mpr hne, (show M + 1 ≠ 0 by linarith)]
  linarith
