import OMAStatements.S_mo_350278

namespace OMA.P_mo_350278
open MeasureTheory Filter Set Topology
open OMA.S_mo_350278
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate
noncomputable section

private lemma norm_product_le {k : ℕ} {v : Fin k → ℂ} {C : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ C) : ‖∏ i, v i‖ ≤ C ^ k := by
  rw [norm_prod]
  simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ ↦ norm_nonneg (v i)) (fun i _ ↦ hv i)

/-- Fubini expresses a moment of a path integral as an integral over tuples of times. -/
private lemma integrate_power {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {F : Ω × ℝ → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, ‖F z‖ ≤ C) (k : ℕ) :
    (∫ ω, (∫ t, F (ω, t) ∂ν) ^ k ∂μ) =
      ∫ t : Fin k → ℝ, (∫ ω, ∏ i, F (ω, t i) ∂μ) ∂Measure.pi (fun _ ↦ ν) := by
  let ρ := Measure.pi (fun _ : Fin k ↦ ν)
  let P := fun z : Ω × (Fin k → ℝ) ↦ ∏ i, F (z.1, z.2 i)
  have hP : Measurable P := Finset.measurable_fun_prod _ fun i _ ↦
    hF.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hI : Integrable P (μ.prod ρ) :=
    Integrable.of_bound hP.aestronglyMeasurable (C ^ k)
      (Eventually.of_forall fun z ↦ norm_product_le fun i ↦ hC (z.1, z.2 i))
  calc
    _ = ∫ ω, (∫ t, P (ω, t) ∂ρ) ∂μ := by
      congr 1
      funext ω
      simpa [P, ρ] using (integral_fintype_prod_eq_pow (ι := Fin k) (μ := ν) (fun t ↦ F (ω, t))).symm
    _ = ∫ z, P z ∂μ.prod ρ := (integral_prod P hI).symm
    _ = _ := integral_prod_symm P hI

private lemma tendsto_integrated_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {A : ℕ → Ω × ℝ → ℝ} {B : Ω × ℝ → ℝ}
    (hA : ∀ n, Measurable (A n)) (hB : Measurable B)
    (hfd : ∀ (k : ℕ) (t : Fin k → ℝ),
      Tendsto (fun n ↦ μ.map ((measurable_pi_lambda _ fun i ↦
        (hA n).comp (measurable_id.prodMk (measurable_const (a := t i)))).aemeasurable))
        atTop (𝓝 (μ.map ((measurable_pi_lambda _ fun i ↦
         hB.comp (measurable_id.prodMk (measurable_const (a := t i)))).aemeasurable))))
    {K : ℝ × ℝ → ℂ} (hK : Measurable K)
    (hcont : ∀ t, Continuous (fun x ↦ K (t, x))) {C : ℝ} (hC : ∀ z, ‖K z‖ ≤ C)
    (k : ℕ) :
    Tendsto (fun n ↦ ∫ ω, (∫ t, K (t, A n (ω, t)) ∂ν) ^ k ∂(μ : Measure Ω))
      atTop (𝓝 (∫ ω, (∫ t, K (t, B (ω, t)) ∂ν) ^ k ∂(μ : Measure Ω))) := by
  let ρ := Measure.pi (fun _ : Fin k ↦ ν)
  let P (D : Ω × ℝ → ℝ) (z : (Fin k → ℝ) × Ω) :=
    ∏ i, K (z.1 i, D (z.2, z.1 i))
  have hP (D : Ω × ℝ → ℝ) (hD : Measurable D) : Measurable (P D) :=
    Finset.measurable_fun_prod _ fun i _ ↦
      let ht := (measurable_pi_apply i).comp (measurable_fst (β := Ω))
      hK.comp (ht.prodMk (hD.comp (measurable_snd.prodMk ht)))
  have hnorm (D : Ω × ℝ → ℝ) (z) : ‖P D z‖ ≤ C ^ k :=
    norm_product_le fun i ↦ hC (z.1 i, D (z.2, z.1 i))
  have hswap (D : Ω × ℝ → ℝ) (hD : Measurable D) :
      (∫ ω, (∫ t, K (t, D (ω, t)) ∂ν) ^ k ∂(μ : Measure Ω)) =
        ∫ t, (∫ ω, P D (t, ω) ∂(μ : Measure Ω)) ∂ρ :=
    integrate_power (hK.comp (measurable_snd.prodMk hD)) (fun z ↦ hC (z.2, D z)) k
  simp_rw [hswap _ (hA _), hswap B hB]
  apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ C ^ k * (μ : Measure Ω).real univ)
  · exact Eventually.of_forall fun n ↦ (hP (A n) (hA n)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun t ↦
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω ↦ hnorm (A n) (t, ω))
  · exact integrable_const _
  · refine Eventually.of_forall fun t ↦ ?_
    let φ : BoundedContinuousFunction (Fin k → ℝ) ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun v ↦ ∏ i, K (t i, v i))
      (continuous_finsetProd _ fun i _ ↦ (hcont (t i)).comp (continuous_apply i))
      (C ^ k) (fun v ↦ norm_product_le fun i ↦ hC (t i, v i))
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp (hfd k t) φ
    have eq (D : Ω × ℝ → ℝ) (hD : Measurable D) :
        (∫ v, φ v ∂(μ.map ((measurable_pi_lambda _ fun i ↦ hD.comp
            (measurable_id.prodMk (measurable_const (a := t i)))).aemeasurable) :
            Measure (Fin k → ℝ))) = ∫ ω, P D (t, ω) ∂(μ : Measure Ω) :=
      integral_map ((measurable_pi_lambda _ fun i ↦ hD.comp
        (measurable_id.prodMk (measurable_const (a := t i)))).aemeasurable)
        φ.continuous.aestronglyMeasurable
    rw [show (fun n ↦ ∫ v, φ v ∂(μ.map ((measurable_pi_lambda _ fun i ↦
      (hA n).comp (measurable_id.prodMk (measurable_const (a := t i)))).aemeasurable) :
        Measure (Fin k → ℝ))) = fun n ↦ ∫ ω, P (A n) (t, ω) ∂(μ : Measure Ω) from
      funext fun n ↦ eq (A n) (hA n), eq B hB] at ht
    exact ht

private def clip (m : ℕ) (x : ℝ) : ℝ := max (-(m : ℝ)) (min (m : ℝ) x)

private lemma clip_lipschitz (m : ℕ) : LipschitzWith 1 (clip m) := by
  unfold clip
  convert ((LipschitzWith.id.min_const (m : ℝ)).const_max (-(m : ℝ))) using 1
  funext x
  rw [min_comm]
  rfl

private lemma clip_zero (m : ℕ) : clip m 0 = 0 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [clip, min_eq_right hm, max_eq_right (neg_nonpos.mpr hm)]

private lemma norm_clip_le (m : ℕ) (x : ℝ) : ‖clip m x‖ ≤ (m : ℝ) := by
  rw [Real.norm_eq_abs, abs_le]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact ⟨le_max_left _ _, max_le ((neg_nonpos.mpr hm).trans hm) (min_le_left _ _)⟩

private lemma norm_clip_le_norm (m : ℕ) (x : ℝ) : ‖clip m x‖ ≤ ‖x‖ := by
  simpa [dist_eq_norm, clip_zero] using (clip_lipschitz m).dist_le_mul x 0

private lemma clip_eq_of_abs_le {m : ℕ} {x : ℝ} (hx : |x| ≤ (m : ℝ)) :
    clip m x = x := by
  obtain ⟨ha, hb⟩ := abs_le.mp hx
  rw [clip, min_eq_right hb, max_eq_right ha]

private def window (m : ℕ) : Set ℝ := Icc (-(m : ℝ)) (m : ℝ)

private def windowMeasure (m : ℕ) : Measure ℝ := volume.restrict (window m)

private instance (m : ℕ) : IsFiniteMeasure (windowMeasure m) :=
  Real.isFiniteMeasure_restrict_Icc _ _

private def clipLp (m : ℕ) (u : RealL2) : RealL2 :=
  (clip_lipschitz m).compLp (clip_zero m) u

private def cutLp (m : ℕ) (u : RealL2) : RealL2 :=
  ((Lp.memLp (clipLp m u)).indicator measurableSet_Icc).toLp
    ((window m).indicator (clipLp m u))

/-- Clipping the amplitudes and restricting the time interval gives a bounded inner product test. -/
private def clippedInner (m : ℕ) (h u : RealL2) : ℝ :=
  inner ℝ (clipLp m u) (cutLp m h)

private def kernel (m : ℕ) (h : RealL2) (z : ℝ × ℝ) : ℂ :=
  ((clip m z.2 * clip m (h z.1) : ℝ) : ℂ) * Complex.I

private lemma kernel_measurable (m : ℕ) (h : RealL2) : Measurable (kernel m h) := by
  unfold kernel
  have hclip := (clip_lipschitz m).continuous.measurable
  exact (Complex.continuous_ofReal.measurable.comp
    ((hclip.comp measurable_snd).mul
      (hclip.comp ((Lp.stronglyMeasurable h).measurable.comp measurable_fst)))).mul_const _

private lemma kernel_continuous (m : ℕ) (h : RealL2) (t : ℝ) :
    Continuous (fun x ↦ kernel m h (t, x)) := by
  change Continuous (fun x ↦ ((clip m x * clip m (h t) : ℝ) : ℂ) * Complex.I)
  exact (Complex.continuous_ofReal.comp ((clip_lipschitz m).continuous.mul_const _)).mul_const _

private lemma norm_kernel_le (m : ℕ) (h : RealL2) (z : ℝ × ℝ) :
    ‖kernel m h z‖ ≤ (m : ℝ) ^ 2 := by
  simp only [kernel, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, pow_two]
  exact mul_le_mul (norm_clip_le _ _) (norm_clip_le _ _) (norm_nonneg _) (Nat.cast_nonneg _)

private lemma clippedInner_eq (m : ℕ) (h u : RealL2) :
    clippedInner m h u = ∫ t, clip m (u t) * clip m (h t) ∂windowMeasure m := by
  rw [clippedInner, L2.inner_def]
  simp only [Real.inner_apply]
  rw [windowMeasure, ← integral_indicator (show MeasurableSet (window m) from measurableSet_Icc)]
  refine integral_congr_ae ?_
  filter_upwards [((Lp.memLp (clipLp m h)).indicator measurableSet_Icc).coeFn_toLp,
    (clip_lipschitz m).coeFn_compLp (clip_zero m) u,
    (clip_lipschitz m).coeFn_compLp (clip_zero m) h] with t ht hu hh
  change cutLp m h t = (window m).indicator (clipLp m h) t at ht
  change clipLp m u t = clip m (u t) at hu
  change clipLp m h t = clip m (h t) at hh
  rw [ht, hu]
  by_cases hm : t ∈ window m
  · simp [hm, hh]
  · simp [hm]

private def innerTest (m : ℕ) (h u : RealL2) : ℂ :=
  (clippedInner m h u : ℂ) * Complex.I

private lemma innerTest_eq (m : ℕ) (h u : RealL2) :
    innerTest m h u = ∫ t, kernel m h (t, u t) ∂windowMeasure m := by
  simp only [innerTest, kernel, clippedInner_eq, integral_mul_const]
  congr 1
  exact (integral_ofReal (𝕜 := ℂ) (f := fun t ↦ clip m (u t) * clip m (h t))).symm

private lemma innerTest_continuous (m : ℕ) (h : RealL2) :
    Continuous (innerTest m h) := by
  unfold innerTest clippedInner
  have hc : Continuous (clipLp m) :=
    (clip_lipschitz m).continuous_compLp (clip_zero m)
  exact (Complex.continuous_ofReal.comp (hc.inner continuous_const)).mul_const _

private lemma innerTest_bounded (m : ℕ) (h u : RealL2) :
    ‖innerTest m h u‖ ≤ (m : ℝ) ^ 2 * (windowMeasure m).real univ := by
  rw [innerTest_eq]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun t ↦ norm_kernel_le m h (t, u t))

private lemma tendsto_innerTest (h u : RealL2) :
    Tendsto (fun m ↦ innerTest m h u) atTop (𝓝 ((inner ℝ u h : ℂ) * Complex.I)) := by
  have hmeas (v : RealL2) : Measurable (fun t : ℝ ↦ v t) := (Lp.stronglyMeasurable v).measurable
  have hlim : Tendsto (fun m ↦ ∫ t, (window m).indicator
      (fun s ↦ clip m (u s) * clip m (h s)) t) atTop (𝓝 (∫ t, u t * h t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ))
      (bound := fun t ↦ ‖u t * h t‖)
    · refine Eventually.of_forall fun m ↦ Measurable.aestronglyMeasurable ?_
      have hc := (clip_lipschitz m).continuous.measurable
      exact ((hc.comp (hmeas u)).mul (hc.comp (hmeas h))).indicator measurableSet_Icc
    · refine Eventually.of_forall fun m ↦ Eventually.of_forall fun t ↦ ?_
      by_cases ht : t ∈ window m
      · simp only [indicator_of_mem ht, norm_mul]
        exact mul_le_mul (norm_clip_le_norm _ _) (norm_clip_le_norm _ _)
          (norm_nonneg _) (norm_nonneg _)
      · rw [indicator_of_notMem ht, norm_zero]
        exact norm_nonneg _
    · simpa only [Real.inner_apply] using (L2.integrable_inner (𝕜 := ℝ) u h).norm
    · refine Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' ?_
      have hg (a : ℝ) : ∀ᶠ m : ℕ in atTop, a ≤ (m : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)
      filter_upwards [hg |t|, hg |u t|, hg |h t|] with m ht hu hh
      have hmem : t ∈ window m := abs_le.mp ht
      rw [indicator_of_mem (s := window m) hmem,
        clip_eq_of_abs_le hu, clip_eq_of_abs_le hh]
  have hwindow (m : ℕ) : MeasurableSet (window m) := measurableSet_Icc
  simp_rw [integral_indicator (hwindow _)] at hlim
  have hlim' : Tendsto (fun m ↦ clippedInner m h u) atTop (𝓝 (inner ℝ u h)) := by
    simpa only [clippedInner_eq, windowMeasure,
      L2.inner_def, Real.inner_apply] using hlim
  exact ((Complex.continuous_ofReal.tendsto _).comp hlim').mul_const _

private lemma integral_exp_eq_of_moments {E : Type*} [MeasurableSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Z : E → ℂ} (hZ : Measurable Z) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖Z x‖ ≤ C)
    (heq : ∀ k : ℕ, (∫ x, Z x ^ k ∂μ) = ∫ x, Z x ^ k ∂ν) :
    (∫ x, Complex.exp (Z x) ∂μ) = ∫ x, Complex.exp (Z x) ∂ν := by
  let S (n : ℕ) (x : E) := ∑ k ∈ Finset.range n, Z x ^ k / (k.factorial : ℂ)
  have hSm (n : ℕ) : Measurable (S n) := Finset.measurable_fun_sum _ fun k _ ↦
    (hZ.pow_const k).div_const _
  have hterm (x : E) (k : ℕ) :
      ‖Z x ^ k / (k.factorial : ℂ)‖ ≤ C ^ k / (k.factorial : ℝ) := by
    simp only [norm_div, norm_pow, Complex.norm_natCast]
    gcongr
    exact hbound x
  have hS (n : ℕ) (x : E) : ‖S n x‖ ≤ Real.exp C :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm x k).trans
      (Real.sum_le_exp_of_nonneg hC n))
  have hlim (ρ : Measure E) [IsFiniteMeasure ρ] :
      Tendsto (fun n ↦ ∫ x, S n x ∂ρ) atTop (𝓝 (∫ x, Complex.exp (Z x) ∂ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.exp C)
    · exact Eventually.of_forall fun n ↦ (hSm n).aestronglyMeasurable
    · exact Eventually.of_forall fun n ↦ Eventually.of_forall (hS n)
    · exact integrable_const _
    · exact Eventually.of_forall fun x ↦ by
        rw [Complex.exp_eq_exp_ℂ]
        exact (NormedSpace.expSeries_div_hasSum_exp (Z x)).tendsto_sum_nat
  apply tendsto_nhds_unique (hlim μ)
  apply (hlim ν).congr
  intro n
  have form (ρ : Measure E) [IsFiniteMeasure ρ] :
      (∫ x, S n x ∂ρ) =
        ∑ k ∈ Finset.range n, (∫ x, Z x ^ k ∂ρ) / (k.factorial : ℂ) := by
    dsimp only [S]
    rw [integral_finsetSum]
    · simp_rw [integral_div]
    · intro k _
      exact Integrable.of_bound ((hZ.pow_const k).div_const _).aestronglyMeasurable _
        (Eventually.of_forall fun x ↦ hterm x k)
  simp only [form, heq]

private lemma integral_exp_tendsto (ρ : ProbabilityMeasure RealL2) (h : RealL2) :
    Tendsto (fun m ↦ ∫ u, Complex.exp (innerTest m h u) ∂(ρ : Measure RealL2))
      atTop (𝓝 (charFun (ρ : Measure RealL2) h)) := by
  rw [charFun_apply]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
  · exact Eventually.of_forall fun m ↦
      (Complex.continuous_exp.comp (innerTest_continuous m h)).aestronglyMeasurable
  · exact Eventually.of_forall fun m ↦ Eventually.of_forall fun u ↦
      (Complex.norm_exp_ofReal_mul_I _).le
  · exact integrable_const _
  · exact Eventually.of_forall fun u ↦ (Complex.continuous_exp.tendsto _).comp (tendsto_innerTest h u)

private lemma moment_under_law {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hf₂ : ∀ x, MemLp (fun t ↦ f (x, t)) 2 volume)
    (Y : Ω → ℝ) (hY : Measurable Y) (m k : ℕ) (h : RealL2) :
    (∫ u, innerTest m h u ^ k ∂(μ.map (((slice f hf hf₂).property.comp hY).aemeasurable) :
      Measure RealL2)) =
      ∫ ω, (∫ t, kernel m h (t, f (Y ω, t)) ∂windowMeasure m) ^ k ∂(μ : Measure Ω) := by
  rw [ProbabilityMeasure.toMeasure_map, integral_map (f := fun u ↦ innerTest m h u ^ k)
    ((slice f hf hf₂).property.comp hY).aemeasurable
    ((innerTest_continuous m h).pow k).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  change innerTest m h ((slice f hf hf₂).val (Y ω)) ^ k = _
  rw [innerTest_eq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hf₂ (Y ω)).coeFn_toLp] with t ht
  change (slice f hf hf₂).val (Y ω) t = f (Y ω, t) at ht
  rw [ht]

end
end OMA.P_mo_350278

open MeasureTheory Filter Set Topology OMA.S_mo_350278 OMA.P_mo_350278
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_350278.main := by
  intro Ω _ μ f g hf hg hf₂ hg₂ Xn X hXn hX
  dsimp only
  intro htight hfd
  let laws : ℕ → ProbabilityMeasure RealL2 := fun n ↦
    μ.map (((slice f hf hf₂).property.comp (hXn n)).aemeasurable)
  let law : ProbabilityMeasure RealL2 := μ.map (((slice g hg hg₂).property.comp hX).aemeasurable)
  change IsTightMeasureSet (Set.range fun n ↦ (laws n : Measure RealL2)) at htight
  change Tendsto (fun n ↦ levyProkhorovDist (laws n : Measure RealL2) (law : Measure RealL2))
    atTop (𝓝 0)
  have hc : IsCompact (closure (range laws)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext ν
    constructor
    · rintro ⟨ρ, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨laws n, ⟨n, rfl⟩, rfl⟩
  -- The characteristic functions identify every cluster law.
  have hweak : Tendsto laws atTop (𝓝 law) := by
    apply hc.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun n ↦ subset_closure (mem_range_self n))
    intro ρ _ hρ
    obtain ⟨seq, hseq, hlimit⟩ := hρ.tendsto_subseq
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFun
    funext h
    have hmoment (m k : ℕ) :
        (∫ u, innerTest m h u ^ k ∂(ρ : Measure RealL2)) =
          ∫ u, innerTest m h u ^ k ∂(law : Measure RealL2) := by
      let test : BoundedContinuousFunction RealL2 ℂ :=
        BoundedContinuousFunction.ofNormedAddCommGroup (fun u ↦ innerTest m h u ^ k)
          ((innerTest_continuous m h).pow k)
          (((m : ℝ) ^ 2 * (windowMeasure m).real univ) ^ k) (fun u ↦ by
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (innerTest_bounded m h u) _)
      have hsub := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
        hlimit test
      let A (n : ℕ) (z : Ω × ℝ) := f (Xn n z.1, z.2)
      let B (z : Ω × ℝ) := g (X z.1, z.2)
      have hA (n : ℕ) : Measurable (A n) :=
        hf.measurable.comp (((hXn n).comp measurable_fst).prodMk measurable_snd)
      have hB : Measurable B :=
        hg.measurable.comp ((hX.comp measurable_fst).prodMk measurable_snd)
      have hfull := tendsto_integrated_moments μ (windowMeasure m) hA hB
        (fun k t ↦ hfd k t) (kernel_measurable m h) (kernel_continuous m h)
        (norm_kernel_le m h) k
      have hfull' : Tendsto (fun n ↦ ∫ u, innerTest m h u ^ k ∂(laws n : Measure RealL2))
          atTop (𝓝 (∫ u, innerTest m h u ^ k ∂(law : Measure RealL2))) := by
        have hlaw (n : ℕ) := moment_under_law μ f hf hf₂ (Xn n) (hXn n) m k h
        have hlast := moment_under_law μ g hg hg₂ X hX m k h
        convert hfull using 1
        · funext n
          exact hlaw n
        · rw [show (∫ u, innerTest m h u ^ k ∂(law : Measure RealL2)) = _ from hlast]
      exact tendsto_nhds_unique hsub (hfull'.comp hseq.tendsto_atTop)
    apply tendsto_nhds_unique (integral_exp_tendsto ρ h)
    apply (integral_exp_tendsto law h).congr
    intro m
    symm
    exact integral_exp_eq_of_moments (innerTest_continuous m h).measurable (by positivity)
      (innerTest_bounded m h) (hmoment m)
  have hmetr := (LevyProkhorov.probabilityMeasureHomeomorph (Ω := RealL2)).continuous.tendsto law
  exact tendsto_iff_dist_tendsto_zero.mp (hmetr.comp hweak)
