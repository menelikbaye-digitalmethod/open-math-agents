import OMAStatements.S_mo_163438

/-!
# Proof for mo-163438

Disproves `X_p ⊆ B(ℝ)` for every `p ∈ (1, ∞]` using `f₀ = Set.indicator (Set.Icc (-1/2) (1/2)) 1`.
-/

namespace OMA.P_mo_163438

section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology VectorMeasure FourierTransform

noncomputable def f0 : ℝ → ℂ :=
  Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => (1 : ℂ))

lemma f0_aestronglyMeasurable : AEStronglyMeasurable f0 volume :=
  (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable

lemma f0_norm_le (x : ℝ) : ‖f0 x‖ ≤ 1 := by
  by_cases hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)
  · rw [f0, Set.indicator_of_mem hx, norm_one]
  · rw [f0, Set.indicator_of_notMem hx, norm_zero]; exact zero_le_one

lemma f0_memLp_top : MemLp f0 ⊤ volume :=
  memLp_top_of_bound f0_aestronglyMeasurable 1 (ae_of_all _ f0_norm_le)

lemma f0_integrable : Integrable f0 volume := by
  rw [f0, integrable_indicator_iff measurableSet_Icc]
  refine integrableOn_const ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

lemma f0_memLp {p : ℝ≥0∞} (hp : 1 < p) : MemLp f0 p volume := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    exact f0_memLp_top
  have hp_pos : (0 : ℝ) < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans hp)) hp_top
  refine (integrable_norm_rpow_iff f0_aestronglyMeasurable
    (ne_of_gt (zero_lt_one.trans hp)) hp_top).mp ?_
  have h_eq : (fun x : ℝ => ‖f0 x‖ ^ p.toReal) =
      Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [f0, Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_one, Real.one_rpow]
    · rw [f0, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero,
        Real.zero_rpow (ne_of_gt hp_pos)]
  rw [h_eq, integrable_indicator_iff measurableSet_Icc]
  refine integrableOn_const ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

lemma fourier_f0_continuous : Continuous (𝓕 f0) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ f0_integrable

lemma fourier_f0_norm_le_one (y : ℝ) : ‖𝓕 f0 y‖ ≤ 1 := by
  rw [Real.fourier_real_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  have h_norm : (fun v : ℝ => ‖𝐞 (-(v * y)) • f0 v‖) =
      Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => (1 : ℝ)) := by
    ext v
    rw [Circle.norm_smul]
    by_cases hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [f0, Set.indicator_of_mem hv, norm_one, Set.indicator_of_mem hv]
    · rw [f0, Set.indicator_of_notMem hv, norm_zero, Set.indicator_of_notMem hv]
  rw [h_norm, integral_indicator measurableSet_Icc]
  simp
  norm_num

lemma fourier_f0_norm_le_inv (y : ℝ) (hy : y ≠ 0) : ‖𝓕 f0 y‖ ≤ 1 / |y| := by
  have h_eq : 𝓕 f0 y = ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp ((-2 * Real.pi * (y : ℂ) * Complex.I) * (v : ℂ)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h_ind : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * y) * Complex.I) • f0 v) =
        Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2))
          (fun v : ℝ => Complex.exp ((-2 * Real.pi * (y : ℂ) * Complex.I) * (v : ℂ))) := by
      ext v
      by_cases hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [f0, Set.indicator_of_mem hv, Set.indicator_of_mem hv, smul_eq_mul, mul_one]
        congr 1
        push_cast
        ring
      · rw [f0, Set.indicator_of_notMem hv, smul_zero, Set.indicator_of_notMem hv]
    rw [h_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  rw [h_eq]
  set c : ℂ := -2 * Real.pi * (y : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, hy, Complex.I_ne_zero, or_self, not_false_eq_true]
  let F : ℝ → ℂ := fun v => Complex.exp (c * (v : ℂ)) / c
  have hF : ∀ v ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      HasDerivAt F (Complex.exp (c * (v : ℂ))) v := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c v := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul c)
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (v : ℂ)) * c) v :=
      (Complex.hasDerivAt_exp _).comp v h1
    simpa [F, mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hint : IntervalIntegrable (fun v : ℝ => Complex.exp (c * (v : ℂ))) volume (-1 / 2) (1 / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have h_sub : F (1 / 2) - F (-1 / 2) =
      (Complex.exp (↑(-Real.pi * y) * Complex.I) -
        Complex.exp (↑(Real.pi * y) * Complex.I)) / c := by
    simp only [F, ← sub_div]
    congr 2
    · congr 1; simp only [c]; push_cast; ring
    · congr 1; simp only [c]; push_cast; ring
  rw [h_sub, norm_div]
  have h_n1 : ‖Complex.exp (↑(-Real.pi * y) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I (-Real.pi * y)
  have h_n2 : ‖Complex.exp (↑(Real.pi * y) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I (Real.pi * y)
  have h_num : ‖Complex.exp (↑(-Real.pi * y) * Complex.I) -
      Complex.exp (↑(Real.pi * y) * Complex.I)‖ ≤ 2 := by
    calc
      ‖Complex.exp (↑(-Real.pi * y) * Complex.I) -
          Complex.exp (↑(Real.pi * y) * Complex.I)‖
        ≤ ‖Complex.exp (↑(-Real.pi * y) * Complex.I)‖ +
            ‖Complex.exp (↑(Real.pi * y) * Complex.I)‖ := norm_sub_le _ _
      _ = 2 := by rw [h_n1, h_n2]; norm_num
  have h_den : ‖c‖ = 2 * Real.pi * |y| := by
    simp only [c, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
  have h_cpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h_pi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  calc
    ‖Complex.exp (↑(-Real.pi * y) * Complex.I) -
        Complex.exp (↑(Real.pi * y) * Complex.I)‖ / ‖c‖
      ≤ 2 / (2 * Real.pi * |y|) := by
        rw [← h_den]
        exact div_le_div_of_nonneg_right h_num h_cpos.le
    _ = 1 / (Real.pi * |y|) := by ring
    _ ≤ 1 / (1 * |y|) := by gcongr
    _ = 1 / |y| := by ring

lemma fourier_f0_memLp {p : ℝ≥0∞} (hp : 1 < p) : MemLp (𝓕 f0) p volume := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    exact memLp_top_of_bound fourier_f0_continuous.aestronglyMeasurable 1
      (ae_of_all _ fourier_f0_norm_le_one)
  have hp_pos : (0 : ℝ) < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans hp)) hp_top
  have hp_gt1 : 1 < p.toReal := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top]
  refine (integrable_norm_rpow_iff fourier_f0_continuous.aestronglyMeasurable
    (ne_of_gt (zero_lt_one.trans hp)) hp_top).mp ?_
  let g1 : ℝ → ℝ := Set.indicator (Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ))
  let g2 : ℝ → ℝ := Set.indicator (Ioi (1 : ℝ)) (fun t => t ^ (-p.toReal))
  let g3 : ℝ → ℝ := Set.indicator (Iio (-1 : ℝ)) (fun t => (-t) ^ (-p.toReal))
  have hg1 : Integrable g1 volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    refine integrableOn_const ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hg2 : Integrable g2 volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hg3 : Integrable g3 volume := by
    have h_eq : g3 = fun t => g2 (-t) := by
      ext t
      simp only [g3, g2, Set.indicator, mem_Iio, mem_Ioi]
      split_ifs with h1 h2 h2
      · rfl
      · linarith
      · linarith
      · rfl
    rw [h_eq]
    exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hg2
  have h_bound : ∀ y : ℝ, ‖‖𝓕 f0 y‖ ^ p.toReal‖ ≤ g1 y + g2 y + g3 y := by
    intro y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hg1_nn : 0 ≤ g1 y := Set.indicator_nonneg (fun _ _ => zero_le_one) y
    have hg2_nn : 0 ≤ g2 y :=
      Set.indicator_nonneg (fun t ht => Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _) y
    have hg3_nn : 0 ≤ g3 y :=
      Set.indicator_nonneg (fun t ht => Real.rpow_nonneg (by linarith [mem_Iio.mp ht]) _) y
    rcases le_or_gt |y| 1 with hy | hy
    · have hy_mem : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
      have h1 : ‖𝓕 f0 y‖ ^ p.toReal ≤ 1 := by
        calc
          ‖𝓕 f0 y‖ ^ p.toReal ≤ 1 ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) (fourier_f0_norm_le_one y) hp_pos.le
          _ = 1 := Real.one_rpow _
      have hg1_eq : g1 y = 1 := Set.indicator_of_mem hy_mem _
      linarith
    · have hy_ne : y ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hy
        linarith
      have h_inv : ‖𝓕 f0 y‖ ≤ |y| ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← one_div]
        exact fourier_f0_norm_le_inv y hy_ne
      have h_pow : ‖𝓕 f0 y‖ ^ p.toReal ≤ |y| ^ (-p.toReal) := by
        calc
          ‖𝓕 f0 y‖ ^ p.toReal ≤ (|y| ^ (-1 : ℝ)) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) h_inv hp_pos.le
          _ = |y| ^ ((-1 : ℝ) * p.toReal) :=
            (Real.rpow_mul (abs_nonneg y) (-1) p.toReal).symm
          _ = |y| ^ (-p.toReal) := by ring_nf
      rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
      · have hy_mem : y ∈ Iio (-1 : ℝ) := mem_Iio.mpr (by rw [abs_of_neg hy_neg] at hy; linarith)
        have hg3_eq : g3 y = |y| ^ (-p.toReal) := by
          dsimp only [g3]
          rw [Set.indicator_of_mem hy_mem, abs_of_neg hy_neg]
        linarith
      · have hy_mem : y ∈ Ioi (1 : ℝ) := mem_Ioi.mpr (by rw [abs_of_pos hy_pos] at hy; exact hy)
        have hg2_eq : g2 y = |y| ^ (-p.toReal) := by
          dsimp only [g2]
          rw [Set.indicator_of_mem hy_mem, abs_of_pos hy_pos]
        linarith
  exact ((hg1.add hg2).add hg3).mono'
    (fourier_f0_continuous.norm.rpow_const (fun _ => Or.inr hp_pos.le)).aestronglyMeasurable
    (ae_of_all _ h_bound)

lemma complexMeasure_variation_isFinite (μ : ComplexMeasure ℝ) :
    IsFiniteMeasure μ.variation := by
  have hle : μ.variation ≤
      (ComplexMeasure.re μ).totalVariation + (ComplexMeasure.im μ).totalVariation := by
    refine VectorMeasure.variation_le_of_forall_enorm_le (fun s _ => ?_)
    by_cases hs : MeasurableSet s
    · have hre : (ComplexMeasure.re μ) s = (μ s).re := rfl
      have him : (ComplexMeasure.im μ) s = (μ s).im := rfl
      have h1 : ‖μ s‖ ≤ |(ComplexMeasure.re μ) s| + |(ComplexMeasure.im μ) s| := by
        rw [hre, him]
        exact Complex.norm_le_abs_re_add_abs_im (μ s)
      have h2 : ‖μ s‖ₑ ≤ ‖(ComplexMeasure.re μ) s‖ₑ + ‖(ComplexMeasure.im μ) s‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [Real.norm_eq_abs] using h1
      exact h2.trans (add_le_add
        (SignedMeasure.enorm_le_totalVariation _ s)
        (SignedMeasure.enorm_le_totalVariation _ s))
    · simp [μ.not_measurable hs]
  exact isFiniteMeasure_of_le _ hle

lemma fourierStieltjes_continuous (μ : ComplexMeasure ℝ) :
    Continuous (OMA.S_mo_163438.fourierStieltjes μ) := by
  have : IsFiniteMeasure μ.variation := complexMeasure_variation_isFinite μ
  unfold OMA.S_mo_163438.fourierStieltjes
  refine VectorMeasure.continuous_of_dominated ?_ ?_ (integrable_const (1 : ℝ)) ?_
  · intro y
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
  · intro y
    refine ae_of_all _ (fun x => ?_)
    simp [Circle.norm_coe]
  · refine ae_of_all _ (fun x => ?_)
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))

lemma f0_not_continuous : ¬ Continuous f0 := by
  intro hcont
  have htend_arg : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ => f0 (1 / 2 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (f0 (1 / 2))) :=
    (hcont.tendsto (1 / 2)).comp htend_arg
  have hval : f0 (1 / 2) = 1 := by
    rw [f0, Set.indicator_of_mem (by norm_num : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2))]
  have hseq : ∀ n : ℕ, f0 (1 / 2 + 1 / ((n : ℝ) + 1)) = 0 := by
    intro n
    have hnot : (1 / 2 : ℝ) + 1 / ((n : ℝ) + 1) ∉ Icc (-1 / 2 : ℝ) (1 / 2) := by
      simp only [mem_Icc, not_and, not_le]
      intro _
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [f0, Set.indicator_of_notMem hnot]
  have htend' : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [hseq, hval] using htend
  exact absurd (tendsto_nhds_unique htend' tendsto_const_nhds) (by norm_num)

end

end OMA.P_mo_163438

section

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_163438.main := by
  intro p hp
  refine ⟨OMA.P_mo_163438.f0, OMA.P_mo_163438.f0_memLp hp, OMA.P_mo_163438.f0_memLp_top,
    OMA.P_mo_163438.fourier_f0_memLp hp,
    OMA.P_mo_163438.fourier_f0_memLp (by simp : (1 : ℝ≥0∞) < ⊤), ?_⟩
  rintro ⟨μ, hμ⟩
  have hcont : Continuous OMA.P_mo_163438.f0 := by
    rw [← hμ]
    exact OMA.P_mo_163438.fourierStieltjes_continuous μ
  exact OMA.P_mo_163438.f0_not_continuous hcont

end
