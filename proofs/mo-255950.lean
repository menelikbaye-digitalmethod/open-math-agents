import OMAStatements.S_mo_255950

/- Crux. For every measurable set Ω in Space 2 and every sequence f : ℕ → Space 2 → ℝ,
   if every f n is C¹ with compact support, if ∑ₙ ∫ ‖f n x‖ₑ dx < ∞, and if
   for every i : Fin 2, ∑ₙ ∫ ‖(fderiv ℝ (f n) x) (EuclideanSpace.single i 1)‖ₑ dx < ∞,
   then IsSBV Ω (fun x => ∑' n, f n x). All norm integrals are Lebesgue integrals
   of nonnegative functions on the whole plane. The distributional derivative in
   coordinate i has Lebesgue density ∑' n, (fderiv ℝ (f n) x) (EuclideanSpace.single i 1).
-/

open OMA.S_mo_255950
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal

namespace OMA
namespace Mo255950

private abbrev Plane := Space 2

private noncomputable def coord (i : Fin 2) (f : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

private theorem continuous_coord {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 2) :
    Continuous (coord i f) :=
  (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const

private theorem series_integrable {f : ℕ → Plane → ℝ} (hf : ∀ n, Continuous (f n))
    (hs : (∑' n, ∫⁻ x, ‖f n x‖ₑ) ≠ ⊤) :
    Integrable (fun x => ∑' n, f n x) ∧
      (∀ᵐ x ∂(volume : Measure Plane), Summable (fun n => f n x)) := by
  have hm n : AEMeasurable (fun x => ‖f n x‖ₑ) volume :=
    (hf n).measurable.enorm.aemeasurable
  have hfin : (∫⁻ x, ∑' n, ‖f n x‖ₑ) < ⊤ := by
    rw [lintegral_tsum hm]
    exact hs.lt_top
  have ha : ∀ᵐ x ∂(volume : Measure Plane), Summable (fun n => f n x) :=
    (ae_lt_top' (AEMeasurable.tsum hm) hfin.ne).mono fun x hx =>
      (tsum_enorm_ne_top_iff_summable_norm.mp hx.ne).of_norm
  refine ⟨⟨?_, ?_⟩, ha⟩
  · exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (continuous_finsetSum (Finset.range n) fun j _ => hf j).aestronglyMeasurable)
      (ha.mono fun x hx => hx.tendsto_sum_tsum_nat)
  · exact (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt hfin

private theorem integral_series_mul {f : ℕ → Plane → ℝ} {g : Plane → ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hs : (∑' n, ∫⁻ x, ‖f n x‖ₑ) ≠ ⊤) :
    (∫ x, (∑' n, f n x) * g x) = ∑' n, ∫ x, f n x * g x := by
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  simp_rw [← tsum_mul_right]
  apply integral_tsum fun n => ((hf n).mul hg).aestronglyMeasurable
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal C * (∑' n, ∫⁻ x, ‖f n x‖ₑ))
  · exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.lt_top).ne
  · rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => by
      rw [← lintegral_const_mul _ (hf n).measurable.enorm]
      apply lintegral_mono
      intro x
      change ‖f n x * g x‖ₑ ≤ ENNReal.ofReal C * ‖f n x‖ₑ
      rw [enorm_mul, mul_comm]
      have hx : ‖g x‖ₑ ≤ ENNReal.ofReal C := by
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hC x)
      gcongr

private theorem density_integral {g φ : Plane → ℝ} (hg : Integrable g)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ᵛ x, φ x ∂•((volume : Measure Plane).withDensityᵥ g)) =
      ∫ x, g x * φ x := by
  let μp := (volume : Measure Plane).withDensity fun x => ENNReal.ofReal (g x)
  let μn := (volume : Measure Plane).withDensity fun x => ENNReal.ofReal (-g x)
  have : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hg.2
  have : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm b a
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg]
  change (∫ᵛ x, φ x ∂•(μp.toSignedMeasure - μn.toSignedMeasure)) = _
  have hi (μ : Measure Plane) [IsFiniteMeasure μ] : μ.toSignedMeasure.Integrable φ := by
    simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      hφ.integrable_of_hasCompactSupport hc (μ := μ)
  rw [VectorMeasure.integral_sub_vectorMeasure (hi μp) (hi μn), ← hflip,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  have hp : AEMeasurable (fun x => ENNReal.ofReal (g x)) volume := hg.aemeasurable.ennreal_ofReal
  have hn : AEMeasurable (fun x => ENNReal.ofReal (-g x)) volume := hg.neg.aemeasurable.ennreal_ofReal
  rw [show μp = _ from rfl, show μn = _ from rfl,
    integral_withDensity_eq_integral_toReal_smul₀ hp (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) φ,
    integral_withDensity_eq_integral_toReal_smul₀ hn (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) φ]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  rw [← integral_sub (hg.pos_part.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hC))
    (hg.neg_part.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hC))]
  congr 1
  funext x
  rw [← sub_mul]
  by_cases h : 0 ≤ g x
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]

private theorem sbv_series (Ω : Set Plane) (hΩ : MeasurableSet Ω)
    (f : ℕ → Plane → ℝ)
    (hf : ∀ n, ContDiff ℝ 1 (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (hs : (∑' n, ∫⁻ x, ‖f n x‖ₑ) ≠ ⊤)
    (hd : ∀ i, (∑' n, ∫⁻ x, ‖coord i (f n) x‖ₑ) ≠ ⊤) :
    IsSBV Ω (fun x => ∑' n, f n x) := by
  let g (i : Fin 2) (x : Plane) := ∑' n, coord i (f n) x
  have hgi i : Integrable (g i) :=
    (series_integrable (fun n => continuous_coord (hf n) i) (hd i)).1
  refine ⟨(series_integrable (fun n => (hf n).continuous) hs).1.integrableOn,
    (fun i => (volume : Measure Plane).withDensityᵥ (g i)), (fun _ => ∅), ?_, ?_⟩
  · simp
  intro i
  refine ⟨?_, ?_⟩
  · simp only [iUnion_empty, sdiff_empty, SignedMeasure.totalVariation_eq_variation]
    rw [VectorMeasure.variation_restrict hΩ, Measure.variation_withDensityᵥ (hgi i)]
    exact Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous _ _)
  intro φ hφ hφc hφΩ
  have hzero {x : Plane} (hx : x ∉ Ω) : φ x = 0 := by
    by_contra hn
    exact hx (hφΩ (subset_tsupport _ hn))
  have hzero' {x : Plane} (hx : x ∉ Ω) : coord i φ x = 0 := by
    by_contra hn
    exact hx (hφΩ (tsupport_fderiv_apply_subset ℝ _ (subset_tsupport _ hn)))
  change (∫ x in Ω, (∑' n, f n x) * coord i φ x) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hzero' hx])]
  have hind : Ω.indicator φ = φ := by
    funext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · simp [hx, hzero hx]
  rw [← VectorMeasure.integral_indicator hΩ, hind, density_integral (hgi i) hφ.continuous hφc]
  change (∫ x, (∑' n, f n x) * coord i φ x) =
    -(∫ x, (∑' n, coord i (f n) x) * φ x)
  rw [integral_series_mul (fun n => (hf n).continuous) (continuous_coord hφ i)
    (hφc.fderiv_apply ℝ _) hs,
    integral_series_mul (fun n => continuous_coord (hf n) i) hφ.continuous hφc (hd i),
    ← tsum_neg]
  apply tsum_congr
  intro n
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((continuous_coord (hf n) i).mul hφ.continuous).integrable_of_hasCompactSupport
      ((hc n).fderiv_apply ℝ _ |>.mul_right)
  · exact ((hf n).continuous.mul (continuous_coord hφ i)).integrable_of_hasCompactSupport
      ((hc n).mul_right)
  · exact ((hf n).continuous.mul hφ.continuous).integrable_of_hasCompactSupport ((hc n).mul_right)
  · exact fun x _ => (hf n).differentiable (by norm_num) x
  · exact fun x _ => hφ.differentiable (by norm_num) x

private noncomputable def baseBump : ContDiffBump (0 : Plane) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def bump (p : Plane) (r : ℝ) (x : Plane) : ℝ :=
  baseBump (r⁻¹ • (x - p))

private theorem bump_smooth (p : Plane) (r : ℝ) : ContDiff ℝ 1 (bump p r) :=
  baseBump.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

private theorem bump_compact (p : Plane) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (bump p r) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r)
  intro x hx
  change bump p r x ≠ 0 at hx
  by_contra hy
  refine hx (baseBump.zero_of_le_dist ?_)
  change 1 ≤ dist (r⁻¹ • (x - p)) 0
  have hdist : r ≤ dist x p := le_of_not_gt fun h => hy (Metric.mem_closedBall.mpr h.le)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm]
  simpa only [inv_mul_cancel₀ hr.ne'] using
    (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hr.le))

private theorem bump_self (p : Plane) (r : ℝ) : bump p r p = 1 := by
  simp only [bump, sub_self, smul_zero]
  apply baseBump.one_of_mem_closedBall
  exact Metric.mem_closedBall_self (by change 0 ≤ (1 : ℝ) / 2; norm_num)

private theorem bump_coord (p : Plane) (r : ℝ) (i : Fin 2) (x : Plane) :
    coord i (bump p r) x = r⁻¹ * coord i baseBump (r⁻¹ • (x - p)) := by
  have hA : HasFDerivAt (fun y : Plane => r⁻¹ • (y - p))
      (r⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
    ((hasFDerivAt_id x).sub_const p).const_smul r⁻¹
  have hB : Differentiable ℝ (baseBump : Plane → ℝ) :=
    (baseBump.contDiff (n := 1)).differentiable (by norm_num)
  have h := ((hB (r⁻¹ • (x - p))).hasFDerivAt.comp x hA).fderiv
  simp only [Function.comp_def] at h
  change fderiv ℝ (bump p r) x = _ at h
  unfold coord
  rw [h]
  simp [smul_eq_mul]

private theorem plane_integral_rescale (g : Plane → ℝ) (p : Plane) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, g (r⁻¹ • (x - p))) = r ^ 2 * ∫ x, g x := by
  calc
    _ = ∫ x, g (r⁻¹ • x) :=
      integral_sub_right_eq_self (fun x : Plane => g (r⁻¹ • x)) p
    _ = _ := by
      simpa [smul_eq_mul, Plane, Space] using
        Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) g hr

private theorem lintegral_series_ne_top {f : ℕ → Plane → ℝ}
    (hf : ∀ n, Integrable (f n))
    (hs : Summable (fun n => ∫ x, ‖f n x‖)) :
    (∑' n, ∫⁻ x, ‖f n x‖ₑ) ≠ ⊤ := by
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hf _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hs]
  exact ENNReal.ofReal_ne_top

private theorem bump_series (a : ℕ → Plane) :
    let f := fun n : ℕ => bump (a n) ((1 / 2 : ℝ) ^ n)
    (∑' n, ∫⁻ x, ‖f n x‖ₑ) ≠ ⊤ ∧
      ∀ i, (∑' n, ∫⁻ x, ‖coord i (f n) x‖ₑ) ≠ ⊤ := by
  dsimp only
  have hr (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := by positivity
  constructor
  · apply lintegral_series_ne_top
    · intro n
      exact (bump_smooth _ _).continuous.integrable_of_hasCompactSupport (bump_compact _ (hr n))
    · have hmass (n : ℕ) :
          (∫ x, ‖bump (a n) ((1 / 2 : ℝ) ^ n) x‖) =
          (1 / 4 : ℝ) ^ n * ∫ x, ‖baseBump x‖ := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
        exact plane_integral_rescale (fun x => ‖baseBump x‖) (a n) (hr n).le
      simp_rw [hmass]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  · intro i
    apply lintegral_series_ne_top
    · intro n
      exact (continuous_coord (bump_smooth _ _) i).integrable_of_hasCompactSupport
        ((bump_compact _ (hr n)).fderiv_apply ℝ _)
    · have hmass (n : ℕ) :
          (∫ x, ‖coord i (bump (a n) ((1 / 2 : ℝ) ^ n)) x‖) =
          (1 / 2 : ℝ) ^ n * ∫ x, ‖coord i baseBump x‖ := by
        simp_rw [bump_coord, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hr n).le)]
        rw [integral_const_mul, plane_integral_rescale (fun x => ‖coord i baseBump x‖) _ (hr n).le]
        field_simp [(hr n).ne']
      simp_rw [hmass]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

private theorem mem_sInfinity_of_ae_blowup (Ω : Set Plane) (u : Plane → ℝ) (x : Plane)
    (hx : x ∈ Ω) (hu : ∀ y, 0 ≤ u y)
    (hp : ∀ t : ℝ, ∃ δ > 0,
      ∀ᵐ y ∂(volume : Measure Plane), y ∈ Metric.ball x δ → y ∈ Ω ∧ t < u y) :
    x ∈ SInfinity Ω u := by
  refine ⟨hx, ?_, 0, ?_⟩
  · intro t hz
    obtain ⟨δ, hδ, ht⟩ := hp t
    have heq : (fun r : ℝ => volume (Metric.ball x r ∩ {y ∈ Ω | t < u y}) /
        (ENNReal.ofReal r) ^ 2) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => ENNReal.ofReal Real.pi := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      have hm : volume (Metric.ball x r ∩ {y ∈ Ω | t < u y}) =
          volume (Metric.ball x r) := by
        apply measure_congr
        filter_upwards [ht] with y hy
        apply propext
        exact ⟨fun h => h.1, fun h => ⟨h, hy (Metric.ball_subset_ball hr.2.le h)⟩⟩
      rw [hm, EuclideanSpace.volume_ball_fin_two, mul_comm, ENNReal.mul_div_cancel_right]
      · exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hr.1)
      · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hzero : (0 : ℝ≥0∞) = ENNReal.ofReal Real.pi :=
      tendsto_nhds_unique hz (tendsto_const_nhds.congr' heq.symm)
    exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' hzero.symm
  · have hemp : {y ∈ Ω | u y < 0} = ∅ := eq_empty_iff_forall_notMem.mpr
      fun y hy => (not_lt_of_ge (hu y)) hy.2
    simp [HasZeroDensityAt, hemp]

private theorem dense_poles (a : ℕ → Plane) (Ω : Set Plane) (hΩ : IsOpen Ω) :
    ∃ u : Plane → ℝ, IsSBV Ω u ∧ Set.range a ∩ Ω ⊆ SInfinity Ω u := by
  let f := fun n : ℕ => bump (a (Nat.unpair n).1) ((1 / 2 : ℝ) ^ n)
  have hf n : ContDiff ℝ 1 (f n) := bump_smooth _ _
  obtain ⟨hs, hd⟩ := bump_series (fun n => a (Nat.unpair n).1)
  have hnonneg (n : ℕ) (x : Plane) : 0 ≤ f n x := baseBump.nonneg
  have ha := (series_integrable (fun n => (hf n).continuous) hs).2
  refine ⟨fun x => ∑' n, f n x, sbv_series Ω hΩ.measurableSet f hf
    (fun n => bump_compact _ (by positivity)) hs hd, ?_⟩
  intro x hx
  obtain ⟨⟨j, rfl⟩, hx⟩ := hx
  apply mem_sInfinity_of_ae_blowup Ω _ (a j) hx (fun y => tsum_nonneg (fun n => hnonneg n y))
  intro t
  obtain ⟨m, hm⟩ := exists_nat_gt t
  let e : ℕ ↪ ℕ := ⟨Nat.pair j, fun _ _ h => (Nat.pair_eq_pair.mp h).2⟩
  let s := (Finset.range m).map e
  have hterm (k : ℕ) : f (e k) (a j) = 1 := by
    change bump (a (Nat.unpair (Nat.pair j k)).1) _ (a j) = 1
    rw [Nat.unpair_pair, bump_self]
  have hsum : (∑ n ∈ s, f n (a j)) = (m : ℝ) := by
    simp [s, hterm]
  have hOpen : IsOpen {y : Plane | t < ∑ n ∈ s, f n y} :=
    isOpen_lt continuous_const (continuous_finsetSum s fun n _ => (hf n).continuous)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (hΩ.inter hOpen) (a j) ⟨hx, by
      change t < ∑ n ∈ s, f n (a j)
      rwa [hsum]⟩
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ha] with y hy hyball
  exact ⟨(hball hyball).1, ((hball hyball).2 : t < ∑ n ∈ s, f n y).trans_le
    (hy.sum_le_tsum s (fun n _ => hnonneg n y))⟩

end Mo255950
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255950.main) := by
  intro h
  let Ω : Set (Space 2) := Metric.ball 0 1
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  obtain ⟨u, hu, hsing⟩ := Mo255950.dense_poles (denseSeq (Space 2)) Ω hΩ
  have hcover : Ω ⊆ closure (SInfinity Ω u) := by
    apply Set.Subset.trans _ (closure_mono hsing)
    simpa only [image_preimage_eq_inter_range, inter_comm] using
      (denseRange_denseSeq (Space 2)).subset_closure_image_preimage_of_isOpen hΩ
  have hdim : 1 < dimH (closure (SInfinity Ω u)) := by
    have hdim' : dimH Ω = 2 := by
      rw [Real.dimH_of_nonempty_interior]
      · simp [Space]
      · rw [hΩ.interior_eq]
        exact ⟨0, Metric.mem_ball_self zero_lt_one⟩
    calc
      (1 : ℝ≥0∞) < 2 := by norm_num
      _ = dimH Ω := hdim'.symm
      _ ≤ dimH (closure (SInfinity Ω u)) := dimH_mono hcover
  have htop := hausdorffMeasure_of_lt_dimH (d := 1) hdim
  have hlt := h 2 (by decide) Ω hΩ Metric.isBounded_ball u hu
  norm_num at hlt
  exact hlt.ne htop
