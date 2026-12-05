import OMAStatements.S_mo_435482

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Claude435482

/-- `liminf` is superadditive on `[0, ∞]`-valued functions, along any filter. -/
lemma liminf_add_liminf_le {ι : Type*} {L : Filter ι} (u v : ι → ℝ≥0∞) :
    liminf u L + liminf v L ≤ liminf (fun i => u i + v i) L := by
  simp only [liminf_eq_iSup_iInf]
  refine ENNReal.biSup_add_biSup_le' ⟨univ, univ_mem⟩ ⟨univ, univ_mem⟩ fun s hs t ht => ?_
  refine le_iSup₂_of_le (s ∩ t) (inter_mem hs ht) (le_iInf₂ fun a ha => ?_)
  exact add_le_add (biInf_le _ ha.1) (biInf_le _ ha.2)

/-- A finite sum of liminfs is at most the liminf of the sum. -/
lemma sum_liminf_le {ι κ : Type*} {L : Filter ι} (S : Finset κ) (u : κ → ι → ℝ≥0∞) :
    ∑ k ∈ S, liminf (u k) L ≤ liminf (fun i => ∑ k ∈ S, u k i) L := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (liminf_add_liminf_le (u a) _)

/-- Pointwise approximation: `a ≤ liminf_N s_N(a)`, where `s_N(a)` counts the levels
`(k+1)/N < a`, `k < N²`, each with weight `1/N`. -/
lemma le_liminf_step (a : ℝ≥0∞) :
    a ≤ liminf (fun N : ℕ => ∑ k ∈ Finset.range (N * N),
      ({b : ℝ≥0∞ | ENNReal.ofReal ((k + 1) / N) < b}).indicator
        (fun _ => ENNReal.ofReal (1 / N)) a) atTop := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨q, hrq, hqa⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hrq' : (r : ℝ) < q := by exact_mod_cast ENNReal.coe_lt_coe.mp hrq
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (q : ℝ) (1 / ((q : ℝ) - r)))
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hNq : (q : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) (hN₀.trans_le (by exact_mod_cast hN))
  have hNr : 1 / ((q : ℝ) - r) < N :=
    lt_of_le_of_lt (le_max_right _ _) (hN₀.trans_le (by exact_mod_cast hN))
  have hqr : 0 < (q : ℝ) - r := by linarith
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt q.coe_nonneg hNq
  set m := ⌊(N : ℝ) * q⌋₊ with hm
  have hmN : m ≤ N * N := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_left hNq.le hNpos.le
  have hm_lb : (N : ℝ) * q - 1 < m := Nat.sub_one_lt_floor _
  calc (r : ℝ≥0∞) ≤ ENNReal.ofReal (m * (1 / N)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_one_div, le_div_iff₀ hNpos]
        have : 1 / ((q : ℝ) - r) * ((q : ℝ) - r) = 1 := by field_simp
        nlinarith
    _ = ∑ k ∈ Finset.range m, ENNReal.ofReal (1 / N) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ = ∑ k ∈ Finset.range m, ({b : ℝ≥0∞ | ENNReal.ofReal ((k + 1) / N) < b}).indicator
          (fun _ => ENNReal.ofReal (1 / N)) a := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [indicator_of_mem]
        show ENNReal.ofReal ((k + 1) / N) < a
        refine lt_of_le_of_lt ?_ hqa
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hNpos]
        have hk' : k + 1 ≤ m := Finset.mem_range.mp hk
        have : ((k : ℝ) + 1) ≤ m := by exact_mod_cast hk'
        have h2 : (m : ℝ) ≤ N * q := Nat.floor_le (by positivity)
        linarith
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hmN)

/-- The step function never exceeds its argument. -/
lemma step_le (N : ℕ) (a : ℝ≥0∞) (j : ℕ) :
    ∑ k ∈ Finset.range j, ({b : ℝ≥0∞ | ENNReal.ofReal ((k + 1) / N) < b}).indicator
      (fun _ => ENNReal.ofReal (1 / N)) a ≤ a := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : ENNReal.ofReal ((j + 1) / N) < a
    · calc _ ≤ ∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (1 / N) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le
        _ = ENNReal.ofReal ((j + 1) / N) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            push_cast
            ring
        _ ≤ a := hj.le
    · rw [Finset.sum_range_succ, indicator_of_notMem (show a ∉ _ from hj), add_zero]
      exact ih

/-- The hard implication for general filters: the open-set liminf condition gives the liminf
inequality for lower integrals of functions with open superlevel sets. -/
lemma lintegral_le_liminf {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {L : Filter ι} {μ : Measure Ω} {μs : ι → Measure Ω}
    (h : ∀ U, IsOpen U → μ U ≤ liminf (fun i => μs i U) L)
    (g : Ω → ℝ≥0∞) (hg : ∀ t, IsOpen {x | t < g x}) :
    ∫⁻ x, g x ∂μ ≤ liminf (fun i => ∫⁻ x, g x ∂(μs i)) L := by
  rcases L.eq_or_neBot with rfl | hL
  · simp
  set s : ℕ → Ω → ℝ≥0∞ := fun N x => ∑ k ∈ Finset.range (N * N),
      ({b : ℝ≥0∞ | ENNReal.ofReal ((k + 1) / N) < b}).indicator
        (fun _ => ENNReal.ofReal (1 / N)) (g x) with hs
  have hU : ∀ (N k : ℕ), IsOpen {x | ENNReal.ofReal ((k + 1) / N) < g x} := fun N k => hg _
  have hs_eq : ∀ N x, s N x = ∑ k ∈ Finset.range (N * N),
      ({x | ENNReal.ofReal ((k + 1) / N) < g x}).indicator
        (fun _ => ENNReal.ofReal (1 / N)) x := by
    intro N x
    simp only [hs]
    rfl
  have hs_meas : ∀ N, Measurable (s N) := by
    intro N
    have : s N = fun x => ∑ k ∈ Finset.range (N * N),
        ({x | ENNReal.ofReal ((k + 1) / N) < g x}).indicator
          (fun _ => ENNReal.ofReal (1 / N)) x := funext (hs_eq N)
    rw [this]
    exact Finset.measurable_sum _ fun k _ =>
      measurable_const.indicator (hU N k).measurableSet
  have hs_int : ∀ (ν : Measure Ω) N, ∫⁻ x, s N x ∂ν =
      ∑ k ∈ Finset.range (N * N),
        ENNReal.ofReal (1 / N) * ν {x | ENNReal.ofReal ((k + 1) / N) < g x} := by
    intro ν N
    simp_rw [hs_eq]
    rw [lintegral_finsetSum _ fun k _ =>
      measurable_const.indicator (hU N k).measurableSet]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_indicator_const (hU N k).measurableSet]
  have hs_le : ∀ N x, s N x ≤ g x := fun N x => step_le N (g x) _
  have step : ∀ N, ∫⁻ x, s N x ∂μ ≤ liminf (fun i => ∫⁻ x, g x ∂(μs i)) L := by
    intro N
    rw [hs_int]
    calc ∑ k ∈ Finset.range (N * N),
          ENNReal.ofReal (1 / N) * μ {x | ENNReal.ofReal ((k + 1) / N) < g x}
        ≤ ∑ k ∈ Finset.range (N * N), liminf (fun i => ENNReal.ofReal (1 / N) *
            μs i {x | ENNReal.ofReal ((k + 1) / N) < g x}) L := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
          gcongr
          exact h _ (hU N k)
      _ ≤ liminf (fun i => ∑ k ∈ Finset.range (N * N), ENNReal.ofReal (1 / N) *
            μs i {x | ENNReal.ofReal ((k + 1) / N) < g x}) L := sum_liminf_le _ _
      _ = liminf (fun i => ∫⁻ x, s N x ∂(μs i)) L := by simp_rw [hs_int]
      _ ≤ liminf (fun i => ∫⁻ x, g x ∂(μs i)) L :=
          liminf_le_liminf (Eventually.of_forall fun i => lintegral_mono (hs_le N))
  calc ∫⁻ x, g x ∂μ ≤ ∫⁻ x, liminf (fun N => s N x) atTop ∂μ :=
        lintegral_mono fun x => le_liminf_step (g x)
    _ ≤ liminf (fun N => ∫⁻ x, s N x ∂μ) atTop := lintegral_liminf_le hs_meas
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall step)

/-- Convergence in the initial topology `τ` is convergence of all integrals `∫ f dμ_i`,
`f ∈ C_b(E)`. -/
lemma tendsto_tau_iff {E ι : Type*} [MeasurableSpace E] [TopologicalSpace E] {L : Filter ι}
    (μs : ι → ProbabilityMeasure E) (μ : ProbabilityMeasure E) :
    @Tendsto ι (ProbabilityMeasure E) μs L (@nhds (ProbabilityMeasure E) (OMA.S_mo_435482.tau E) μ)
      ↔ ∀ f : BoundedContinuousFunction E ℝ,
        Tendsto (fun i => ∫ x, f x ∂(μs i : Measure E)) L (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff]
  rfl

/-- Bounded Lipschitz test functions give the limsup inequality for closed sets
(along any filter). This follows the proof of Mathlib's
`tendsto_iff_forall_lipschitz_integral_tendsto`, stopping before its sequential step. -/
lemma limsup_closed_le_of_lipschitz {E ι : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {L : Filter ι} (μs : ι → ProbabilityMeasure E) (μ : ProbabilityMeasure E)
    (h : ∀ f : E → ℝ, (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      Tendsto (fun d => ∫ x, f x ∂(μs d : Measure E)) L (𝓝 (∫ x, f x ∂(μ : Measure E))))
    (F : Set E) (hF : IsClosed F) :
    limsup (fun i => (μs i : Measure E) F) L ≤ (μ : Measure E) F := by
  refine ENNReal.le_of_forall_pos_le_add fun ε ε_pos _ => ?_
  have ε_pos' : (0 : ℝ) < ε := ε_pos
  let fs : ℕ → E → ℝ := fun n ω ↦ thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F ω
  have key₁ : Tendsto (fun n ↦ ∫ ω, fs n ω ∂(μ : Measure E)) atTop
      (𝓝 ((μ : Measure E).real F)) :=
    tendsto_integral_thickenedIndicator_of_isClosed μ hF (δs := fun n ↦ (1 : ℝ) / (n + 1))
      (fun _ ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  have room₁ : (μ : Measure E).real F < (μ : Measure E).real F + ε / 2 := by
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp <| key₁.eventually_lt_const room₁
  have h1 x : fs M x ≤ 1 := thickenedIndicator_le_one _ _ _
  have h2 x : 0 ≤ fs M x := by simp [fs]
  have key₂ : Tendsto (fun i ↦ ∫ ω, fs M ω ∂(μs i : Measure E)) L
      (𝓝 (∫ ω, fs M ω ∂(μ : Measure E))) :=
    h (fs M) ⟨1, fun x ↦ by rw [abs_le]; constructor <;> linarith [h1 x, h2 x]⟩
      ⟨_, lipschitzWith_thickenedIndicator (δ := (1 : ℝ) / (M + 1)) (by positivity) F⟩
  have room₂ : ∫ a, fs M a ∂(μ : Measure E) < ∫ a, fs M a ∂(μ : Measure E) + ε / 2 := by
    linarith
  have ev_near : ∀ᶠ x in L, (μs x : Measure E).real F ≤ ∫ a, fs M a ∂(μ : Measure E) + ε / 2 := by
    refine (key₂.eventually_le_const room₂).mono fun x hx ↦ le_trans ?_ hx
    rw [← integral_indicator_one hF.measurableSet]
    refine integral_mono ?_ (integrable_thickenedIndicator _ _) ?_
    · exact (integrable_indicator_iff hF.measurableSet).mpr (integrable_const _).integrableOn
    · have h : _ ≤ fs M :=
        indicator_le_thickenedIndicator (δ := (1 : ℝ) / (M + 1)) (by positivity) F
      simpa using! h
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [ev_near] with i hi
  have hle : (μs i : Measure E).real F ≤ (μ : Measure E).real F + ε := by
    linarith [hM M le_rfl]
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ F),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add measureReal_nonneg ε_pos'.le]
  exact ENNReal.ofReal_le_ofReal hle

/-- Converting the lower-integral liminf inequality into the Bochner-integral one for
nonnegative bounded continuous functions. Adapted from Mathlib's
`integral_le_liminf_integral_of_forall_isOpen_measure_le_liminf_measure`. -/
lemma integral_le_liminf_of_lintegral {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {L : Filter ι} [L.NeBot]
    {μ : Measure Ω} {μs : ι → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
    {f : BoundedContinuousFunction Ω ℝ} (f_nn : 0 ≤ f)
    (same : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i)) L) :
    ∫ x, (f x) ∂μ ≤ L.liminf (fun i ↦ ∫ x, (f x) ∂(μs i)) := by
  rw [@integral_eq_lintegral_of_nonneg_ae Ω _ μ f (Eventually.of_forall f_nn)
        f.continuous.measurable.aestronglyMeasurable]
  convert! ENNReal.toReal_mono ?_ same
  · simp only [fun i ↦ @integral_eq_lintegral_of_nonneg_ae Ω _ (μs i) f (Eventually.of_forall f_nn)
                        f.continuous.measurable.aestronglyMeasurable]
    let g := BoundedContinuousFunction.comp _ Real.lipschitzWith_toNNReal f
    have bound : ∀ i, ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i) ≤ nndist 0 g := fun i ↦ by
      simpa only [coe_nnreal_ennreal_nndist, measure_univ, mul_one, ge_iff_le] using!
            BoundedContinuousFunction.lintegral_le_edist_mul (μ := μs i) g
    apply ENNReal.liminf_toReal_eq ENNReal.coe_ne_top (Eventually.of_forall bound)
  · apply ne_of_lt
    have obs := fun (i : ι) ↦ @BoundedContinuousFunction.lintegral_nnnorm_le Ω _ _ (μs i) ℝ _ f
    simp only [measure_univ, mul_one] at obs
    apply lt_of_le_of_lt _ (show (‖f‖₊ : ℝ≥0∞) < ∞ from ENNReal.coe_lt_top)
    apply liminf_le_of_le
    · refine ⟨0, .of_forall (by simp)⟩
    · intro x hx
      obtain ⟨i, hi⟩ := hx.exists
      apply le_trans hi
      convert! obs i with x
      have aux := ENNReal.ofReal_eq_coe_nnreal (f_nn x)
      simp only [ContinuousMap.toFun_eq_coe, BoundedContinuousFunction.coe_toContinuousMap] at aux
      rw [aux]
      congr
      exact (Real.norm_of_nonneg (f_nn x)).symm

end Claude435482

open Claude435482 in
theorem OMA.solution : type_of% @OMA.S_mo_435482.main := by
  intro E _ _ _ D _ _ _ μs μ
  tfae_have 1 → 2 := by
    intro hT f ⟨C, hC⟩ hl
    rw [tendsto_tau_iff] at hT
    let f' : BoundedContinuousFunction E ℝ :=
      { toFun := f
        continuous_toFun := hl.choose_spec.continuous
        map_bounded' := ⟨2 * C, fun x y => by
          rw [Real.dist_eq]
          have := abs_sub (f x) (f y)
          linarith [hC x, hC y]⟩ }
    exact hT f'
  tfae_have 2 → 4 := by
    intro h2
    exact limsup_measure_closed_le_iff_liminf_measure_open_ge.mp
      (limsup_closed_le_of_lipschitz μs μ h2)
  tfae_have 4 → 3 := by
    intro h4 f hf c _
    have hg : LowerSemicontinuous (fun x => ENNReal.ofReal (f x - c)) :=
      (ENNReal.continuous_ofReal.comp (continuous_sub_right c)).comp_lowerSemicontinuous hf
        (fun a b hab => ENNReal.ofReal_le_ofReal (by simp only; linarith))
    exact lintegral_le_liminf h4 _ hg.isOpen_preimage
  tfae_have 3 → 1 := by
    intro h3
    rw [tendsto_tau_iff]
    refine BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral fun f f_nn => ?_
    refine integral_le_liminf_of_lintegral f_nn ?_
    simpa using h3 f f.continuous.lowerSemicontinuous 0 (fun x => f_nn x)
  tfae_have 4 → 5 := by
    intro h4 A _ hA
    exact tendsto_measure_of_null_frontier h4 hA
  tfae_have 5 → 4 := by
    intro h5 U hU
    exact le_liminf_measure_open_of_forall_tendsto_measure (fun hE hfr => h5 _ hE hfr) U hU
  tfae_finish
