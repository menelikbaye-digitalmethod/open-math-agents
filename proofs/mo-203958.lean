import OMAStatements.S_mo_203958

-- Credit: @faddat

open MeasureTheory in
theorem OMA.aux_norm {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (u : Lp ℝ 2 μ) (hu : ∀ᵐ x ∂μ, (1 / 2 : ℝ) ≤ |u x|) :
    (1 / 4 : ℝ) * μ.real Set.univ ≤ ‖u‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
  rw [h1, MeasureTheory.L2.inner_def]
  have h2 : ∫ _a, (1 / 4 : ℝ) ∂μ ≤ ∫ a, inner ℝ (u a) (u a) ∂μ := by
    refine integral_mono_ae (integrable_const _) (L2.integrable_inner (𝕜 := ℝ) u u) ?_
    filter_upwards [hu] with x hx
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs]
    nlinarith [abs_nonneg (u x)]
  have h3 : ∫ _a, (1 / 4 : ℝ) ∂μ = (1 / 4 : ℝ) * μ.real Set.univ := by
    rw [integral_const, smul_eq_mul, mul_comm]
  linarith

open MeasureTheory in
theorem OMA.aux_small (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ = volume.restrict (Set.Ioc (0 : ℝ) 1)) (g : Lp ℝ 2 μ) (hg : g ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ E : Set ℝ, MeasurableSet E ∧
      0 < |∫ x in E, g x ∂μ| ∧ |∫ x in E, g x ∂μ| < ε := by
  have hex : ∃ E : Set ℝ, MeasurableSet E ∧ ∫ x in E, g x ∂μ ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    rw [Lp.eq_zero_iff_ae_eq_zero]
    refine Lp.ae_eq_zero_of_forall_setIntegral_eq_zero g (by norm_num) (by norm_num) ?_ ?_
    · intro s _ hs
      exact integrableOn_Lp_of_measure_ne_top g (by norm_num) hs.ne
    · intro s hs _
      exact h s hs
  obtain ⟨E, hE, hc⟩ := hex
  set c : ℝ := ∫ x in E, g x ∂μ with hcdef
  set k : ℝ → ℝ := E.indicator g with hk
  have hkint : Integrable k μ :=
    (integrable_indicator_iff hE).2
      (integrableOn_Lp_of_measure_ne_top g (by norm_num) (measure_ne_top μ E))
  have hkIoc : IntegrableOn k (Set.Ioc (0 : ℝ) 1) volume := by
    rw [hμ] at hkint; exact hkint
  have hkIcc : IntegrableOn k (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 hkIoc
  set G : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, k x with hG
  have hGcont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := by
    have := intervalIntegral.continuousOn_primitive_interval hkIcc
    rwa [Set.uIcc_of_le zero_le_one] at this
  have hG0 : G 0 = 0 := by simp [hG]
  have hGt : ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = ∫ x in Set.Ioc 0 t ∩ E, g x ∂μ := by
    intro t ht
    simp only [hG]
    rw [intervalIntegral.integral_of_le ht.1, ← setIntegral_indicator hE]
    have : μ.restrict (Set.Ioc 0 t) = volume.restrict (Set.Ioc 0 t) := by
      rw [hμ, Measure.restrict_restrict measurableSet_Ioc]
      congr 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, _⟩; exact h1
      · intro h1; exact ⟨h1, h1.1, h1.2.trans ht.2⟩
    rw [this]
  have hG1 : G 1 = c := by
    rw [hGt 1 ⟨zero_le_one, le_rfl⟩, hcdef]
    have : μ.restrict (Set.Ioc 0 1 ∩ E) = μ.restrict E := by
      rw [hμ, Measure.restrict_restrict (measurableSet_Ioc.inter hE),
        Measure.restrict_restrict hE]
      congr 1
      ext x
      simp only [Set.mem_inter_iff]
      tauto
    rw [this]
  set δ : ℝ := min ε |c| / 2 with hδ
  have hcpos : 0 < |c| := abs_pos.2 hc
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδε : δ < ε := by
    rw [hδ]; have := min_le_left ε |c|; linarith
  have hδc : δ ≤ |c| := by
    rw [hδ]; have := min_le_right ε |c|; linarith
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hmem : -δ ∈ Set.Icc (G 1) (G 0) := by
      rw [hG0, hG1]
      rw [abs_of_neg hneg] at hδc
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hGt'⟩ := intermediate_value_Icc' zero_le_one hGcont hmem
    refine ⟨Set.Ioc 0 t ∩ E, measurableSet_Ioc.inter hE, ?_, ?_⟩
    · rw [← hGt t ht, hGt', abs_neg, abs_of_pos hδpos]; exact hδpos
    · rw [← hGt t ht, hGt', abs_neg, abs_of_pos hδpos]; exact hδε
  · have hmem : δ ∈ Set.Icc (G 0) (G 1) := by
      rw [hG0, hG1]
      rw [abs_of_pos hpos] at hδc
      exact ⟨hδpos.le, hδc⟩
    obtain ⟨t, ht, hGt'⟩ := intermediate_value_Icc zero_le_one hGcont hmem
    refine ⟨Set.Ioc 0 t ∩ E, measurableSet_Ioc.inter hE, ?_, ?_⟩
    · rw [← hGt t ht, hGt', abs_of_pos hδpos]; exact hδpos
    · rw [← hGt t ht, hGt', abs_of_pos hδpos]; exact hδε

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203958.main) := by
  intro Hmain
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1) with hμ
  let H : AddSubgroup (Lp ℝ 2 μ) :=
    { carrier := {f | ∀ᵐ x ∂μ, ∃ k : ℤ, f x = k}
      zero_mem' := by
        show ∀ᵐ x ∂μ, ∃ k : ℤ, (0 : Lp ℝ 2 μ) x = k
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
        exact ⟨0, by rw [hx, Pi.zero_apply, Int.cast_zero]⟩
      add_mem' := by
        intro f g hf hg
        show ∀ᵐ x ∂μ, ∃ k : ℤ, (f + g) x = k
        filter_upwards [Lp.coeFn_add f g, hf, hg] with x hx ha hb
        obtain ⟨a, ha⟩ := ha
        obtain ⟨b, hb⟩ := hb
        exact ⟨a + b, by rw [hx, Pi.add_apply, ha, hb, Int.cast_add]⟩
      neg_mem' := by
        intro f hf
        show ∀ᵐ x ∂μ, ∃ k : ℤ, (-f) x = k
        filter_upwards [Lp.coeFn_neg f, hf] with x hx ha
        obtain ⟨a, ha⟩ := ha
        exact ⟨-a, by rw [hx, Pi.neg_apply, ha, Int.cast_neg]⟩ }
  have hHmem : ∀ f : Lp ℝ 2 μ, f ∈ H ↔ ∀ᵐ x ∂μ, ∃ k : ℤ, f x = k := fun f => Iff.rfl
  have hind : ∀ (E : Set ℝ) (hE : MeasurableSet E),
      indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ) ∈ H := by
    intro E hE
    rw [hHmem]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top μ E)
      (c := (1 : ℝ))] with x hx
    rw [hx]
    by_cases hxE : x ∈ E
    · exact ⟨1, by simp [hxE]⟩
    · exact ⟨0, by simp [hxE]⟩
  have hyp : ∀ σ : Lp ℝ 2 μ →L[ℝ] ℝ,
      (∀ h ∈ H, σ h = 0) ∨ Dense (σ '' (H : Set (Lp ℝ 2 μ))) := by
    intro σ
    set g : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm σ with hgdef
    have hσ : ∀ f, σ f = inner ℝ g f := fun f => InnerProductSpace.toDual_symm_apply.symm
    by_cases hg : g = 0
    · left
      intro h _
      rw [hσ, hg, inner_zero_left]
    · right
      have hdense := AddSubgroup.dense_of_not_isolated_zero (H.map σ.toLinearMap.toAddMonoidHom) ?_
      · have hcoe : ((H.map σ.toLinearMap.toAddMonoidHom : AddSubgroup ℝ) : Set ℝ)
            = σ '' (H : Set (Lp ℝ 2 μ)) := by
          ext y; simp
        rwa [hcoe] at hdense
      · intro ε hε
        obtain ⟨E, hE, h1, h2⟩ := OMA.aux_small μ hμ g hg ε hε
        have hval : σ (indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ))
            = ∫ x in E, g x ∂μ := by
          rw [hσ, real_inner_comm, L2.inner_indicatorConstLp_one]
        rcases le_or_gt 0 (∫ x in E, g x ∂μ) with hs | hs
        · rw [abs_of_nonneg hs] at h1 h2
          refine ⟨_, ⟨_, hind E hE, rfl⟩, ?_⟩
          show σ _ ∈ Set.Ioo 0 ε
          rw [hval]; exact ⟨h1, h2⟩
        · rw [abs_of_neg hs] at h1 h2
          refine ⟨_, ⟨_, H.neg_mem (hind E hE), rfl⟩, ?_⟩
          show σ _ ∈ Set.Ioo 0 ε
          rw [map_neg, hval]; exact ⟨h1, h2⟩
  obtain ⟨V, hV⟩ := Hmain (Lp ℝ 2 μ) H hyp
  set f1 : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)
    with hf1
  have hf1V : f1 ∈ V := by
    have : f1 ∈ (V : Set (Lp ℝ 2 μ)) := by
      rw [hV]; exact subset_closure (hind Set.univ MeasurableSet.univ)
    exact this
  have hhalf : (1 / 2 : ℝ) • f1 ∈ closure (H : Set (Lp ℝ 2 μ)) := by
    rw [← hV]; exact V.smul_mem _ hf1V
  obtain ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.1 hhalf (1 / 2) (by norm_num)
  rw [dist_eq_norm] at hdist
  have hae : ∀ᵐ x ∂μ, (1 / 2 : ℝ) ≤ |((1 / 2 : ℝ) • f1 - h) x| := by
    filter_upwards [Lp.coeFn_sub ((1 / 2 : ℝ) • f1) h, Lp.coeFn_smul (1 / 2 : ℝ) f1,
      indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top μ Set.univ) (c := (1 : ℝ)), (hHmem h).1 hh] with x h1 h2 h3 h4
    obtain ⟨k, hk⟩ := h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, hf1, h3, hk]
    simp only [Set.indicator_univ, smul_eq_mul, mul_one]
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      rw [abs_of_nonpos (by linarith)]; linarith
  have hnorm := OMA.aux_norm μ _ hae
  have hμuniv : μ.real Set.univ = 1 := by
    simp [hμ, Measure.real]
  rw [hμuniv] at hnorm
  nlinarith [norm_nonneg ((1 / 2 : ℝ) • f1 - h)]
