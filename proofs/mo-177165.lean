import OMAStatements.S_mo_177165
import Mathlib

namespace OMA.P_mo_177165

open MeasureTheory Set Metric Filter Topology
open scoped Manifold ContDiff

/-- A continuous function that is locally constant on a dense open set and is C^1 in some pair
of charts around a point is locally constant at that point. -/
lemma core (f : ℝ → ℝ) (U : Set ℝ) (hd : Dense U)
    (hloc : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, f y = f x) (hf : Continuous f)
    (e e' : OpenPartialHomeomorph ℝ ℝ) (x0 : ℝ) (hx0 : x0 ∈ e.source) (hfx : f x0 ∈ e'.source)
    (hg : ContDiffAt ℝ 1 (e' ∘ f ∘ e.symm) (e x0)) : ∀ᶠ y in 𝓝 x0, f y = f x0 := by
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = e' ∘ f ∘ e.symm := ⟨_, rfl⟩
  rw [← hgdef] at hg
  have hp0 : e x0 ∈ e.target := e.map_source hx0
  have hev : ∀ᶠ p in 𝓝 (e x0), ContDiffAt ℝ 1 g p ∧ p ∈ e.target ∧ f (e.symm p) ∈ e'.source := by
    have h1 : ∀ᶠ p in 𝓝 (e x0), ContDiffAt ℝ 1 g p := hg.eventually (by simp)
    have h2 : ∀ᶠ p in 𝓝 (e x0), p ∈ e.target := e.open_target.mem_nhds hp0
    have h3 : ∀ᶠ p in 𝓝 (e x0), f (e.symm p) ∈ e'.source := by
      have hc : ContinuousAt (fun p => f (e.symm p)) (e x0) :=
        hf.continuousAt.comp (e.continuousAt_symm hp0)
      refine hc.eventually ?_
      show ∀ᶠ y in 𝓝 (f (e.symm (e x0))), y ∈ e'.source
      rw [e.left_inv hx0]
      exact e'.open_source.mem_nhds hfx
    filter_upwards [h1, h2, h3] with p a b c using ⟨a, b, c⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hdiffOn : DifferentiableOn ℝ g (ball (e x0) r) := fun p hp =>
    ((hball p hp).1.differentiableAt one_ne_zero).differentiableWithinAt
  have hcd : ContDiffOn ℝ 1 g (ball (e x0) r) := fun p hp => (hball p hp).1.contDiffWithinAt
  have hcont : ContinuousOn (deriv g) (ball (e x0) r) :=
    hcd.continuousOn_deriv_of_isOpen isOpen_ball le_rfl
  have hzeroD : ∀ p ∈ ball (e x0) r, e.symm p ∈ U → deriv g p = 0 := by
    intro p hp hpU
    have h1 : ∀ᶠ q in 𝓝 p, f (e.symm q) = f (e.symm p) :=
      (e.continuousAt_symm (hball p hp).2.1).eventually (hloc _ hpU)
    have h2 : g =ᶠ[𝓝 p] fun _ => g p := by
      filter_upwards [h1] with q hq
      rw [hgdef]
      simp only [Function.comp_apply, hq]
    rw [h2.deriv_eq]
    simp
  have hzero : ∀ p ∈ ball (e x0) r, deriv g p = 0 := by
    intro p hp
    by_contra hne
    have hO : ∀ᶠ q in 𝓝 p, q ∈ ball (e x0) r ∧ deriv g q ≠ 0 :=
      Filter.Eventually.and (isOpen_ball.mem_nhds hp)
        ((hcont.continuousAt (isOpen_ball.mem_nhds hp)).eventually_ne hne)
    obtain ⟨ρ, hρ, hρb⟩ := Metric.eventually_nhds_iff_ball.1 hO
    have hsub : ball p ρ ⊆ e.target := fun q hq => (hball q (hρb q hq).1).2.1
    have hopen := e.isOpen_image_symm_of_subset_target isOpen_ball hsub
    obtain ⟨z, hz, hzU⟩ := hd.inter_open_nonempty _ hopen ⟨e.symm p, p, mem_ball_self hρ, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hz
    exact (hρb q hq).2 (hzeroD q (hρb q hq).1 hzU)
  have hconst : ∀ p ∈ ball (e x0) r, g p = g (e x0) := fun p hp =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected hdiffOn
      (fun q hq => hzero q hq) hp (mem_ball_self hr)
  have h3 : ∀ᶠ y in 𝓝 x0, y ∈ e.source ∧ e y ∈ ball (e x0) r :=
    Filter.Eventually.and (e.open_source.mem_nhds hx0)
      ((e.continuousAt hx0).eventually (isOpen_ball.mem_nhds (mem_ball_self hr)))
  filter_upwards [h3] with y hy
  obtain ⟨hys, hyW⟩ := hy
  have h4 := hconst _ hyW
  rw [hgdef] at h4
  simp only [Function.comp_apply, e.left_inv hys, e.left_inv hx0] at h4
  have h5 := (hball _ hyW).2.2
  rw [e.left_inv hys] at h5
  exact e'.injOn h5 hfx h4

/-- smoothness read in the preferred charts -/
lemma glue {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace ℝ M]
    [ChartedSpace ℝ N] (F : M → N) (h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F) (x : M) :
    ContDiffAt ℝ 1 ((chartAt ℝ (F x)) ∘ F ∘ (chartAt ℝ x).symm) (chartAt ℝ x x) := by
  have h1 := (contMDiffAt_iff.1 (h x)).2
  simp only [mfld_simps] at h1
  exact (contDiffWithinAt_univ.1 h1).of_le (by simp)

/-- the test function exists -/
lemma exists_fun : ∃ (U : Set ℝ) (F : ℝ → ℝ), Dense U ∧ Continuous F ∧
    (∀ x ∈ U, ∀ᶠ y in 𝓝 x, F y = F x) ∧ F 2 ≠ F 0 := by
  have hQ : volume (Set.range ((↑) : ℚ → ℝ)) < 1 := by
    rw [(Set.countable_range _).measure_zero volume]
    exact zero_lt_one
  obtain ⟨U, hUQ, hUo, hUv⟩ := Set.exists_isOpen_lt_of_lt _ _ hQ
  have hUd : Dense U := Dense.mono hUQ Rat.denseRange_cast
  have hint : ∀ a b : ℝ, IntervalIntegrable (Uᶜ.indicator fun _ => (1 : ℝ)) volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.1 intervalIntegrable_const).indicator hUo.measurableSet.compl
  refine ⟨U, fun x => ∫ t in (0 : ℝ)..x, Uᶜ.indicator (fun _ => (1 : ℝ)) t, hUd,
    intervalIntegral.continuous_primitive hint 0, ?_, ?_⟩
  · intro x hx
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo x hx
    filter_upwards [ball_mem_nhds x hε] with y hy
    have hsub := intervalIntegral.integral_interval_sub_left (hint 0 y) (hint 0 x)
    have hz : ∫ t in x..y, Uᶜ.indicator (fun _ => (1 : ℝ)) t = 0 := by
      rw [← intervalIntegral.integral_zero (a := x) (b := y) (μ := volume) (E := ℝ)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' := Set.abs_sub_left_of_mem_uIcc ht
      have hy' : |y - x| < ε := by simpa [Real.dist_eq] using hy
      have htU : t ∈ U := hεU (by rw [mem_ball, Real.dist_eq]; linarith)
      simp [htU]
    show (∫ t in (0 : ℝ)..y, Uᶜ.indicator (fun _ => (1 : ℝ)) t)
      = ∫ t in (0 : ℝ)..x, Uᶜ.indicator (fun _ => (1 : ℝ)) t
    linarith
  · show (∫ t in (0 : ℝ)..2, Uᶜ.indicator (fun _ => (1 : ℝ)) t)
      ≠ ∫ t in (0 : ℝ)..0, Uᶜ.indicator (fun _ => (1 : ℝ)) t
    rw [intervalIntegral.integral_same, intervalIntegral.integral_of_le (by norm_num),
      integral_indicator_const _ hUo.measurableSet.compl, smul_eq_mul, mul_one]
    intro h0
    have hfin : volume.restrict (Ioc (0 : ℝ) 2) Uᶜ ≠ ⊤ := by
      rw [Measure.restrict_apply hUo.measurableSet.compl]
      exact ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne
    have h1 : volume.restrict (Ioc (0 : ℝ) 2) Uᶜ = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
      · exact h
      · exact absurd h hfin
    rw [Measure.restrict_apply hUo.measurableSet.compl] at h1
    have h2 : volume (Ioc (0 : ℝ) 2) ≤ volume U + volume (Uᶜ ∩ Ioc (0 : ℝ) 2) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro t ht
      by_cases htU : t ∈ U
      · exact Or.inl htU
      · exact Or.inr ⟨htU, ht⟩
    rw [h1, add_zero, Real.volume_Ioc] at h2
    have h3 := h2.trans_lt hUv
    rw [show (1 : ENNReal) = ENNReal.ofReal 1 by simp, ENNReal.ofReal_lt_ofReal_iff one_pos] at h3
    norm_num at h3

end OMA.P_mo_177165

open MeasureTheory Set Metric Filter Topology OMA.P_mo_177165 in
open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_177165.main := by
  intro H
  obtain ⟨U, F, hUd, hFc, hloc, hne⟩ := exists_fun
  obtain ⟨c, d, -, -, hsm⟩ := H ℝ ℝ ℝ ⟨chartedSpaceSelf ℝ, inferInstance⟩
    ⟨chartedSpaceSelf ℝ, inferInstance⟩ F hFc
  have hl : ∀ x : ℝ, ∀ᶠ y in 𝓝 x, F y = F x := fun x =>
    core F U hUd hloc hFc (@chartAt ℝ _ ℝ _ c x) (@chartAt ℝ _ ℝ _ d (F x)) x
      (@mem_chart_source ℝ ℝ _ _ c x) (@mem_chart_source ℝ ℝ _ _ d (F x))
      (@glue ℝ ℝ _ _ c d F hsm x)
  exact hne (((IsLocallyConstant.iff_eventually_eq F).2 hl).apply_eq_of_preconnectedSpace 2 0)
