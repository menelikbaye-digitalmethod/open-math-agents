import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace OMA.S_mo_350278

noncomputable abbrev RealL2 := Lp ℝ 2 (volume : Measure ℝ)

instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
noncomputable instance : MeasurableSpace RealL2 := borel RealL2
instance : BorelSpace RealL2 := ⟨rfl⟩

/-- The square-integrable slices of a jointly continuous function form a Borel map into
Lebesgue `L²`. The distance to each fixed element is measurable by integration. -/
noncomputable def slice (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hf₂ : ∀ x, MemLp (fun t ↦ f (x, t)) 2 volume) : {F : ℝ → RealL2 // Measurable F} := by
  refine ⟨fun x ↦ (hf₂ x).toLp (fun t ↦ f (x, t)), ?_⟩
  let F : ℝ → RealL2 := fun x ↦ (hf₂ x).toLp (fun t ↦ f (x, t))
  change Measurable F
  have hdist (u : RealL2) : Measurable (fun x ↦ dist (F x) u) := by
    have hm : Measurable (fun z : ℝ × ℝ ↦ (f z - u z.2) ^ 2) :=
      (hf.measurable.sub ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)).pow_const _
    have hi := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have heq (x : ℝ) : Real.sqrt (∫ t, (f (x, t) - u t) ^ 2) = dist (F x) u := by
      have he : (∫ t, (f (x, t) - u t) ^ 2) = ‖F x - u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (F x) u, (hf₂ x).coeFn_toLp] with t ht htx
        change F x t = f (x, t) at htx
        rw [Real.inner_apply, ht, Pi.sub_apply, htx, pow_two]
      simp [he, Real.sqrt_sq, dist_eq_norm]
    have hm' : Measurable (fun x ↦ Real.sqrt (∫ t, (f (x, t) - u t) ^ 2)) :=
      Real.continuous_sqrt.measurable.comp hi
    simpa only [heq] using hm'
  let balls : Set (Set RealL2) := {s | ∃ u r, s = Metric.ball u r}
  have hb : TopologicalSpace.IsTopologicalBasis balls := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro s ⟨u, r, rfl⟩
      exact Metric.isOpen_ball
    · intro u U hu hU
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU u hu
      exact ⟨Metric.ball u r, ⟨u, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  change @Measurable _ _ _ (borel RealL2) F
  rw [borel_eq_generateFrom_of_subbasis hb.eq_generateFrom]
  apply measurable_generateFrom
  rintro s ⟨u, r, rfl⟩
  exact measurableSet_lt (hdist u) measurable_const

/-- The law of the point evaluations at a finite tuple of times. -/
noncomputable def evaluationLaw {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (Y : Ω → ℝ) (hY : Measurable Y) (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    {k : ℕ} (t : Fin k → ℝ) : ProbabilityMeasure (Fin k → ℝ) :=
  μ.map ((measurable_pi_lambda _ fun i ↦
    hf.measurable.comp (hY.prodMk (measurable_const (a := t i)))).aemeasurable)

/-- MathOverflow 350278 asks whether tightness and convergence of all finite-dimensional
laws of the original point evaluations imply convergence of the laws of the Lebesgue
`L²` classes in the Lévy–Prokhorov metric. -/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (f g : ℝ × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf₂ : ∀ x, MemLp (fun t ↦ f (x, t)) 2 volume)
    (hg₂ : ∀ x, MemLp (fun t ↦ g (x, t)) 2 volume)
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ) (hXn : ∀ n, Measurable (Xn n))
    (hX : Measurable X),
    let laws : ℕ → ProbabilityMeasure RealL2 := fun n ↦
      μ.map (((slice f hf hf₂).property.comp (hXn n)).aemeasurable)
    let law : ProbabilityMeasure RealL2 :=
      μ.map (((slice g hg hg₂).property.comp hX).aemeasurable)
    IsTightMeasureSet (Set.range fun n ↦ (laws n : Measure RealL2)) →
    (∀ (k : ℕ) (t : Fin k → ℝ),
      Tendsto (fun n ↦ evaluationLaw μ (Xn n) (hXn n) f hf t) atTop
        (𝓝 (evaluationLaw μ X hX g hg t))) →
    Tendsto (fun n ↦ levyProkhorovDist (laws n : Measure RealL2) (law : Measure RealL2))
      atTop (𝓝 0) := by
  sorry

end OMA.S_mo_350278
