import OMAStatements.S_mo_194987

open MeasureTheory
open scoped ENNReal

theorem setBound_mo_194987 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (p : ℝ)
    (X : Ω → ℝ) (B : Set Ω) (hB : MeasurableSet B) :
    ∫⁻ ω in B, ENNReal.ofReal |X ω| ∂μ ≤ OMA.S_mo_194987.weakNorm μ p X * μ B ^ (1 - 1 / p) := by
  rcases eq_or_ne (μ B) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.mpr h0]
    simp
  · have hle : μ B ^ (1 / p - 1) * ∫⁻ ω in B, ENNReal.ofReal |X ω| ∂μ ≤
        OMA.S_mo_194987.weakNorm μ p X := by
      unfold OMA.S_mo_194987.weakNorm
      exact le_iSup_of_le B (le_iSup_of_le hB (le_iSup_of_le (pos_iff_ne_zero.mpr h0) le_rfl))
    have hfin : μ B ≠ ⊤ := measure_ne_top μ B
    calc ∫⁻ ω in B, ENNReal.ofReal |X ω| ∂μ
        = μ B ^ (1 - 1 / p) * (μ B ^ (1 / p - 1) * ∫⁻ ω in B, ENNReal.ofReal |X ω| ∂μ) := by
          rw [← mul_assoc, ← ENNReal.rpow_add _ _ h0 hfin]
          have : (1 - 1 / p + (1 / p - 1) : ℝ) = 0 := by ring
          rw [this, ENNReal.rpow_zero, one_mul]
      _ ≤ μ B ^ (1 - 1 / p) * OMA.S_mo_194987.weakNorm μ p X := by gcongr
      _ = _ := mul_comm _ _

theorem core_mo_194987 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℝ≥0∞) (hw : Measurable w)
    (f : Ω → ℝ) (hf : Measurable f) (hf0 : 0 ≤ᵐ[μ] f) (hf1 : f ≤ᵐ[μ] 1) (N : ℝ≥0∞) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1)
    (h : ∀ t : ℝ, ∫⁻ ω in {ω | t < f ω}, w ω ∂μ ≤ N * μ {ω | t < f ω} ^ r) :
    ∫⁻ ω, ENNReal.ofReal (f ω) * w ω ∂μ ≤ N * (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ^ r := by
  set G : ℝ → ℝ≥0∞ := fun t => μ {ω | t < f ω} with hG
  have hGanti : Antitone G := fun s t hst => measure_mono (fun ω hω => lt_of_le_of_lt hst hω)
  have hGm : Measurable G := hGanti.measurable
  have hG1 : ∀ t, 1 < t → G t = 0 := by
    intro t ht
    have h1 : ∀ᵐ ω ∂μ, ω ∉ {ω | t < f ω} := by
      filter_upwards [hf1] with ω hω
      have : f ω ≤ 1 := hω
      exact fun hlt : t < f ω => absurd hlt (not_lt.mpr (this.trans ht.le))
    exact measure_eq_zero_iff_ae_notMem.mpr h1
  have e1 : ∫⁻ ω, ENNReal.ofReal (f ω) * w ω ∂μ =
      ∫⁻ t in Set.Ioi 0, ∫⁻ ω in {ω | t < f ω}, w ω ∂μ := by
    have hnn : 0 ≤ᵐ[μ.withDensity w] f := (withDensity_absolutelyContinuous μ w).ae_le hf0
    have h2 := lintegral_eq_lintegral_meas_lt (μ.withDensity w) hnn hf.aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul μ hw hf.ennreal_ofReal] at h2
    calc ∫⁻ ω, ENNReal.ofReal (f ω) * w ω ∂μ
        = ∫⁻ a, (w * fun a => ENNReal.ofReal (f a)) a ∂μ := by
          apply lintegral_congr
          intro ω
          simp [mul_comm]
      _ = ∫⁻ t in Set.Ioi 0, (μ.withDensity w) {a | t < f a} := h2
      _ = _ := by
          apply lintegral_congr
          intro t
          rw [withDensity_apply _ (measurableSet_lt measurable_const hf)]
  have e2 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ∫⁻ t in Set.Ioi 0, G t :=
    lintegral_eq_lintegral_meas_lt μ hf0 hf.aemeasurable
  have hGr : Measurable fun t => G t ^ r := hGm.pow_const r
  have s2 : ∫⁻ t in Set.Ioi (0:ℝ), G t ^ r ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, G t ^ r := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ Set.Ioc (0:ℝ) 1
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ Set.Ioi (0:ℝ) from ht.1)]
    · rw [Set.indicator_of_notMem ht]
      by_cases ht0 : t ∈ Set.Ioi (0:ℝ)
      · have : 1 < t := by
          by_contra hlt
          exact ht ⟨ht0, not_lt.mp hlt⟩
        rw [Set.indicator_of_mem ht0, hG1 t this, ENNReal.zero_rpow_of_pos hr0]
      · rw [Set.indicator_of_notMem ht0]
  have hconj : (r⁻¹).HolderConjugate ((1 - r)⁻¹) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_inv₀ hr0).2 hr1, ?_⟩
    rw [inv_inv, inv_inv]
    ring
  have s3 : ∫⁻ t in Set.Ioc (0:ℝ) 1, G t ^ r ≤ (∫⁻ t in Set.Ioc (0:ℝ) 1, G t) ^ r := by
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioc (0:ℝ) 1)) hconj
      (f := fun t => G t ^ r) (g := fun _ => 1) hGr.aemeasurable aemeasurable_const
    have h4 : ∀ t, (G t ^ r) ^ r⁻¹ = G t := by
      intro t
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply, mul_one, h4, ENNReal.one_rpow, lintegral_const, one_div, inv_inv,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one] at h3
    exact h3
  calc ∫⁻ ω, ENNReal.ofReal (f ω) * w ω ∂μ
      = ∫⁻ t in Set.Ioi 0, ∫⁻ ω in {ω | t < f ω}, w ω ∂μ := e1
    _ ≤ ∫⁻ t in Set.Ioi (0:ℝ), N * G t ^ r := lintegral_mono fun t => h t
    _ = N * ∫⁻ t in Set.Ioi (0:ℝ), G t ^ r := lintegral_const_mul N hGr
    _ ≤ N * (∫⁻ t in Set.Ioc (0:ℝ) 1, G t) ^ r := by
        gcongr
        exact s2.trans s3
    _ ≤ N * (∫⁻ t in Set.Ioi (0:ℝ), G t) ^ r := by
        gcongr
        exact Set.Ioc_subset_Ioi_self
    _ = _ := by rw [e2]

theorem OMA.solution : type_of% @OMA.S_mo_194987.main := by
  intro Ω 𝒜 F μ _ h𝒜 p hp X hX _
  set N := OMA.S_mo_194987.weakNorm μ p X with hN
  rcases eq_or_ne N ⊤ with hNtop | hNtop
  · rw [hNtop]
    exact le_top
  have hXint : Integrable X μ := by
    have h1 := setBound_mo_194987 μ p X Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, ENNReal.one_rpow, mul_one] at h1
    refine ⟨hX.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    exact lt_of_le_of_lt h1 (lt_top_iff_ne_top.mpr hNtop)
  have hr0 : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := by
      rw [div_lt_one (by linarith)]
      exact hp
    linarith
  have hr1 : 1 - 1 / p < 1 := by
    have : 0 < 1 / p := by positivity
    linarith
  have key : ∀ A : Set Ω, MeasurableSet A →
      ∫⁻ ω in A, ENNReal.ofReal |(μ[X | 𝒜]) ω| ∂μ ≤ N * μ A ^ (1 - 1 / p) := by
    intro A hA
    set Y : Ω → ℝ := μ[X | 𝒜] with hY
    set φ : Ω → ℝ := μ[A.indicator (fun _ => (1:ℝ)) | 𝒜] with hφ
    have hYsm : StronglyMeasurable[𝒜] Y := stronglyMeasurable_condExp
    have hYint : Integrable Y μ := integrable_condExp
    have hgsm : StronglyMeasurable[𝒜] fun ω => |Y ω| := hYsm.norm
    have hgm : Measurable fun ω => |Y ω| := (hgsm.measurable).mono h𝒜 le_rfl
    have hφsm : StronglyMeasurable[𝒜] φ := stronglyMeasurable_condExp
    have hφm𝒜 : Measurable[𝒜] φ := hφsm.measurable
    have hφm : Measurable φ := hφm𝒜.mono h𝒜 le_rfl
    have h1int : Integrable (A.indicator (fun _ => (1:ℝ))) μ :=
      (integrable_const (1:ℝ)).indicator hA
    have hφ0 : 0 ≤ᵐ[μ] φ := condExp_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    have hφ1 : φ ≤ᵐ[μ] 1 := by
      have h2 := condExp_mono (m := 𝒜) h1int (integrable_const (1:ℝ))
        (ae_of_all μ fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
      rw [condExp_const h𝒜 (1:ℝ)] at h2
      exact h2
    have hφint : Integrable φ μ := integrable_condExp
    have hgi : Integrable (fun ω => |Y ω|) μ := hYint.abs
    have hprod : Integrable ((fun ω => |Y ω|) * A.indicator (fun _ => (1:ℝ))) μ := by
      have : ((fun ω => |Y ω|) * A.indicator (fun _ => (1:ℝ))) = A.indicator (fun ω => |Y ω|) := by
        funext ω
        by_cases hω : ω ∈ A <;> simp [hω]
      rw [this]
      exact hgi.indicator hA
    have hpull : ∫ ω in A, |Y ω| ∂μ = ∫ ω, |Y ω| * φ ω ∂μ := by
      have h3 := condExp_mul_of_stronglyMeasurable_left (m := 𝒜) (μ := μ) hgsm hprod h1int
      have h4 : ∫ ω, (μ[(fun ω => |Y ω|) * A.indicator (fun _ => (1:ℝ)) | 𝒜]) ω ∂μ =
          ∫ ω, ((fun ω => |Y ω|) * A.indicator (fun _ => (1:ℝ))) ω ∂μ := integral_condExp h𝒜
      have h5 : ∫ ω, ((fun ω => |Y ω|) * A.indicator (fun _ => (1:ℝ))) ω ∂μ = ∫ ω in A, |Y ω| ∂μ := by
        rw [← integral_indicator hA]
        apply integral_congr_ae
        refine ae_of_all _ fun ω => ?_
        by_cases hω : ω ∈ A <;> simp [hω]
      rw [← h5, ← h4]
      exact integral_congr_ae h3
    have hgφint : Integrable (fun ω => |Y ω| * φ ω) μ := by
      have h3 := condExp_mul_of_stronglyMeasurable_left (m := 𝒜) (μ := μ) hgsm hprod h1int
      exact (integrable_congr h3).mp integrable_condExp
    have hL : ∫⁻ ω in A, ENNReal.ofReal |Y ω| ∂μ = ∫⁻ ω, ENNReal.ofReal (φ ω) * ENNReal.ofReal |Y ω| ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgi.restrict (ae_of_all _ fun ω => abs_nonneg _), hpull,
        ofReal_integral_eq_lintegral_ofReal hgφint]
      · apply lintegral_congr
        intro ω
        rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      · filter_upwards [hφ0] with ω hω
        exact mul_nonneg (abs_nonneg _) hω
    have hlevel : ∀ t : ℝ, ∫⁻ ω in {ω | t < φ ω}, ENNReal.ofReal |Y ω| ∂μ ≤
        N * μ {ω | t < φ ω} ^ (1 - 1 / p) := by
      intro t
      have hB𝒜 : MeasurableSet[𝒜] {ω | t < φ ω} := measurableSet_lt measurable_const hφm𝒜
      have hB : MeasurableSet {ω | t < φ ω} := h𝒜 _ hB𝒜
      have h6 := setIntegral_abs_condExp_le (μ := μ) hB𝒜 X
      have h7 : ∫⁻ ω in {ω | t < φ ω}, ENNReal.ofReal |Y ω| ∂μ ≤
          ∫⁻ ω in {ω | t < φ ω}, ENNReal.ofReal |X ω| ∂μ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hgi.restrict (ae_of_all _ fun ω => abs_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal hXint.abs.restrict (ae_of_all _ fun ω => abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal h6
      exact h7.trans (setBound_mo_194987 μ p X _ hB)
    have hcore := core_mo_194987 μ (fun ω => ENNReal.ofReal |Y ω|) hgm.ennreal_ofReal φ hφm hφ0 hφ1 N
      (1 - 1 / p) hr0 hr1 hlevel
    have hφA : ∫⁻ ω, ENNReal.ofReal (φ ω) ∂μ = μ A := by
      rw [← ofReal_integral_eq_lintegral_ofReal hφint hφ0, hφ, integral_condExp h𝒜,
        integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ A)]
    rw [hL]
    rw [hφA] at hcore
    exact hcore
  unfold OMA.S_mo_194987.weakNorm
  refine iSup_le fun A => iSup_le fun hA => iSup_le fun hApos => ?_
  calc μ A ^ (1 / p - 1) * ∫⁻ ω in A, ENNReal.ofReal |(μ[X | 𝒜]) ω| ∂μ
      ≤ μ A ^ (1 / p - 1) * (N * μ A ^ (1 - 1 / p)) := by
        gcongr
        exact key A hA
    _ = N := by
        rw [mul_left_comm, ← ENNReal.rpow_add _ _ hApos.ne' (measure_ne_top μ A)]
        have : (1 / p - 1 + (1 - 1 / p) : ℝ) = 0 := by ring
        rw [this, ENNReal.rpow_zero, mul_one]
