import OMAStatements.S_mo_168970

open MeasureTheory ProbabilityTheory

theorem OMA.mo168970_exists_not_measurable : ∃ A : Set ℝ, ¬ MeasurableSet A := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have hc := MeasurableSpace.countable_countableGeneratingSet (α := ℝ)
  have hle := MeasurableSpace.cardinal_measurableSet_le_continuum
    (s := MeasurableSpace.countableGeneratingSet ℝ)
    (hc.le_aleph0.trans Cardinal.aleph0_le_continuum)
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at hle
  have huniv : {t : Set ℝ | MeasurableSet t} = Set.univ := Set.eq_univ_of_forall hcon
  rw [huniv, Cardinal.mk_univ, Cardinal.mk_set, Cardinal.mk_real] at hle
  exact absurd hle (not_le.2 (Cardinal.cantor _))

theorem OMA.mo168970_measurable_null {μ : Measure ℂ} {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable (fun ω : NullMeasurableSpace ℂ μ => f ω) :=
  fun _ hs => (hf hs).nullMeasurableSet

theorem OMA.mo168970_im_null (c : ℝ) : stdGaussian ℂ {ω : ℂ | ω.im = c} = 0 := by
  have hL : (stdGaussian ℂ).map (Complex.imCLM : ℂ →L[ℝ] ℝ)
      = gaussianReal ((stdGaussian ℂ)[Complex.imCLM])
          (Var[Complex.imCLM; stdGaussian ℂ]).toNNReal :=
    IsGaussian.map_eq_gaussianReal _
  rw [variance_dual_stdGaussian, Complex.imCLM_norm] at hL
  have hset : {ω : ℂ | ω.im = c} = (Complex.imCLM : ℂ →L[ℝ] ℝ) ⁻¹' {c} := by
    ext ω; simp
  rw [hset, ← Measure.map_apply (Complex.imCLM : ℂ →L[ℝ] ℝ).continuous.measurable
    (measurableSet_singleton c), hL]
  apply gaussianReal_absolutelyContinuous _ (by simp)
  exact Real.volume_singleton

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168970.main) := by
  intro hmain
  classical
  obtain ⟨A, hA⟩ := OMA.mo168970_exists_not_measurable
  have : IsProbabilityMeasure (stdGaussian ℂ).completion :=
    ⟨by exact (measure_univ : (stdGaussian ℂ) Set.univ = 1)⟩
  let W : ℂ → NullMeasurableSpace ℂ (stdGaussian ℂ) → ℝ := fun h ω =>
    @inner ℝ ℂ _ h ω + (if h.im = Complex.im ω ∧ h.re ∈ A then 1 else 0)
  have hae : ∀ h : ℂ, ∀ᵐ ω ∂(stdGaussian ℂ).completion, W h ω = @inner ℝ ℂ _ h ω := by
    intro h
    have h0 : (stdGaussian ℂ).completion
        {ω : NullMeasurableSpace ℂ (stdGaussian ℂ) | Complex.im ω = h.im} = 0 :=
      OMA.mo168970_im_null h.im
    rw [ae_iff]
    apply measure_mono_null _ h0
    intro ω hω
    simp only [Set.mem_setOf_eq, W] at hω ⊢
    by_contra hne
    apply hω
    have : ¬ (h.im = ω.im ∧ h.re ∈ A) := fun hh => hne hh.1.symm
    simp [this]
  have hinner : ∀ v : ℂ, Measurable
      (fun ω : NullMeasurableSpace ℂ (stdGaussian ℂ) => @inner ℝ ℂ _ v ω) :=
    fun v => OMA.mo168970_measurable_null (continuous_const.inner continuous_id).measurable
  have hmeas : ∀ h, Measurable (W h) := by
    intro h
    exact (hinner h).congr_ae (Filter.EventuallyEq.symm (hae h))
  have hlaw : ∀ (n : ℕ) (h : Fin n → ℂ) (a : Fin n → ℝ),
      Measure.map (fun ω => ∑ i, a i * W (h i) ω) (stdGaussian ℂ).completion
        = gaussianReal 0 (‖∑ i, a i • h i‖₊ ^ 2) := by
    intro n h a
    set v := ∑ i, a i • h i with hv
    have hall : ∀ᵐ ω ∂(stdGaussian ℂ).completion, ∀ i, W (h i) ω = @inner ℝ ℂ _ (h i) ω :=
      ae_all_iff.2 (fun i => hae (h i))
    have hcongr : (fun ω => ∑ i, a i * W (h i) ω) =ᵐ[(stdGaussian ℂ).completion]
        (fun ω => @inner ℝ ℂ _ v ω) := by
      have hlin : ∀ z : ℂ, ∑ i, a i * @inner ℝ ℂ _ (h i) z = @inner ℝ ℂ _ v z := by
        intro z
        rw [hv, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_left]
      filter_upwards [hall] with ω hω
      simp only [hω]
      exact hlin ω
    rw [Measure.map_congr hcongr]
    have hmap : Measure.map (fun ω : NullMeasurableSpace ℂ (stdGaussian ℂ) => @inner ℝ ℂ _ v ω)
        (stdGaussian ℂ).completion = (stdGaussian ℂ).map (innerSL ℝ v) := by
      ext s hs
      rw [Measure.map_apply (hinner v) hs, Measure.map_apply (innerSL ℝ v).continuous.measurable hs]
      rfl
    rw [hmap, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
    congr 1
    rw [← coe_nnnorm, ← NNReal.coe_pow, Real.toNNReal_coe]
  have key := hmain ℂ (NullMeasurableSpace ℂ (stdGaussian ℂ)) (stdGaussian ℂ).completion W
    inferInstance hmeas hlaw
  obtain ⟨ω, hω⟩ := key.exists
  let g : ℝ → ℂ := fun x => (x : ℂ) + (Complex.im ω : ℂ) * Complex.I
  have hg : Continuous g := by fun_prop
  have hcomp : Measurable (fun x => W (g x) ω) := hω.comp hg.measurable
  have hgim : ∀ x, (g x).im = Complex.im ω := by intro x; simp [g]
  have hgre : ∀ x, (g x).re = x := by intro x; simp [g]
  have hind : Measurable (fun x : ℝ => W (g x) ω - @inner ℝ ℂ _ (g x) ω) :=
    hcomp.sub (hg.inner continuous_const).measurable
  have heq : (fun x : ℝ => W (g x) ω - @inner ℝ ℂ _ (g x) ω)
      = fun x => if x ∈ A then (1 : ℝ) else 0 := by
    funext x
    simp only [W, hgim, hgre, true_and, add_sub_cancel_left]
  rw [heq] at hind
  apply hA
  have hpre := hind (measurableSet_singleton (1 : ℝ))
  convert hpre using 1
  ext x
  by_cases hx : x ∈ A <;> simp [hx]
