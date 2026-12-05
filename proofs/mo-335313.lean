import OMAStatements.S_mo_335313

namespace OMA.P_mo_335313

open MeasureTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The time coordinate is measurable for the predictable sigma-algebra. -/
theorem measurable_fst_pred (𝓕 : Filtration ℝ≥0 m) :
    @Measurable (ℝ≥0 × Ω) ℝ≥0 𝓕.predictable _ Prod.fst := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  refine measurable_of_Ioi fun q => ?_
  have : (Prod.fst : ℝ≥0 × Ω → ℝ≥0) ⁻¹' Ioi q = Ioi q ×ˢ (univ : Set Ω) := by
    ext x; simp
  rw [this]
  exact measurableSet_predictable_Ioi_prod (MeasurableSet.univ)

/-- The predictable sigma-algebra is contained in the product sigma-algebra. -/
theorem pred_le (𝓕 : Filtration ℝ≥0 m) :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
  refine measurableSpace_le_predictable_of_measurableSet ?_ ?_
  · intro A hA
    exact (measurableSet_singleton _).prod (𝓕.le _ _ hA)
  · intro i A hA
    exact measurableSet_Ioi.prod (𝓕.le _ _ hA)

/-- The region `0 < s < t`, `s < T`. -/
def D (Ω : Type*) (T : ℝ≥0) : Set ((ℝ≥0 × Ω) × ℝ) :=
  {x | 0 < x.2 ∧ x.2 < (x.1.1 : ℝ) ∧ x.2 < (T : ℝ)}

theorem measurableSet_D (𝓕 : Filtration ℝ≥0 m) (T : ℝ≥0) :
    @MeasurableSet _ (@Prod.instMeasurableSpace _ _ 𝓕.predictable _) (D Ω T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have h1 : Measurable (fun x : (ℝ≥0 × Ω) × ℝ => ((x.1.1 : ℝ≥0) : ℝ)) :=
    measurable_coe_nnreal_real.comp ((measurable_fst_pred 𝓕).comp measurable_fst)
  have h2 : Measurable (fun x : (ℝ≥0 × Ω) × ℝ => x.2) := measurable_snd
  exact (measurableSet_lt measurable_const h2).inter
    ((measurableSet_lt h2 h1).inter (measurableSet_lt h2 measurable_const))

/-- On the region `D` the map `((t, ω), s) ↦ (s, ω)` is measurable into the predictable
sigma-algebra. -/
theorem measurable_psi (𝓕 : Filtration ℝ≥0 m) (T : ℝ≥0) :
    @Measurable (D Ω T) (ℝ≥0 × Ω)
      (@Subtype.instMeasurableSpace _ _ (@Prod.instMeasurableSpace _ _ 𝓕.predictable _))
      𝓕.predictable (fun x => (x.1.2.toNNReal, x.1.1.2)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  refine measurable_generateFrom ?_
  rintro _ (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · have : (fun x : D Ω T => (x.1.2.toNNReal, x.1.1.2)) ⁻¹' ({⊥} ×ˢ A) = ∅ := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro h
      have h0 : (0 : ℝ) < x.2 := hx.1
      have : x.2.toNNReal = 0 := h
      rw [Real.toNNReal_eq_zero] at this
      linarith
    rw [this]
    exact MeasurableSet.empty
  · have key : (fun x : D Ω T => (x.1.2.toNNReal, x.1.1.2)) ⁻¹' (Ioi i ×ˢ A) =
        Subtype.val ⁻¹' (⋃ q : ℚ, if (i : ℝ) ≤ (q : ℝ) then
          (Ioi (Real.toNNReal q) ×ˢ A) ×ˢ Ioo (i : ℝ) (q : ℝ) else ∅) := by
      ext ⟨⟨⟨t, ω⟩, s⟩, hx⟩
      obtain ⟨h0, hst, hsT⟩ := hx
      simp only [mem_preimage, mem_prod, mem_Ioi, mem_iUnion]
      constructor
      · rintro ⟨his, hω⟩
        have his' : (i : ℝ) < s := (Real.lt_toNNReal_iff_coe_lt).1 his
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hst
        refine ⟨q, ?_⟩
        have hiq : (i : ℝ) ≤ q := by linarith
        rw [if_pos hiq]
        refine ⟨⟨?_, hω⟩, his', hq1⟩
        rw [mem_Ioi, Real.toNNReal_lt_iff_lt_coe (by linarith)]
        exact hq2
      · rintro ⟨q, hq⟩
        by_cases hiq : (i : ℝ) ≤ q
        · rw [if_pos hiq] at hq
          obtain ⟨⟨-, hω⟩, his, -⟩ := hq
          exact ⟨(Real.lt_toNNReal_iff_coe_lt).2 his, hω⟩
        · rw [if_neg hiq] at hq
          exact hq.elim
    rw [key]
    refine measurable_subtype_coe (MeasurableSet.iUnion fun q => ?_)
    split_ifs with hiq
    · refine MeasurableSet.prod ?_ measurableSet_Ioo
      refine measurableSet_predictable_Ioi_prod (𝓕.mono ?_ _ hA)
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans i.2 hiq)]
      exact hiq
    · exact MeasurableSet.empty

end OMA.P_mo_335313

open MeasureTheory Set in
open scoped NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_335313.main := by
  intro Ω m P _ 𝓕 E _ _ _ _ T X hX hC
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have hXm : @Measurable _ _ 𝓕.predictable _ (Function.uncurry X) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact StronglyMeasurable.measurable hX
  constructor
  · have hXm' : Measurable (Function.uncurry X) := hXm.mono (OMA.P_mo_335313.pred_le 𝓕) le_rfl
    have hpair : Measurable (fun x : ℝ × Ω => (x.1.toNNReal, x.2)) :=
      (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
    have hg : Measurable (fun x : ℝ × Ω => ‖X x.1.toNNReal x.2‖ₑ) :=
      (hXm'.comp hpair).enorm
    obtain ⟨C, hC⟩ := hC
    have h1 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T, ‖X s.toNNReal ω‖ₑ) ∂P =
        ∫⁻ s in Ioc (0 : ℝ) T, (∫⁻ ω, ‖X s.toNNReal ω‖ₑ ∂P) :=
      lintegral_lintegral_swap (f := fun (ω : Ω) (s : ℝ) => ‖X s.toNNReal ω‖ₑ)
        (hg.comp measurable_swap).aemeasurable
    have h2 : ∫⁻ s in Ioc (0 : ℝ) T, (∫⁻ ω, ‖X s.toNNReal ω‖ₑ ∂P) < ⊤ := by
      refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => (C : ℝ≥0∞)) measurableSet_Ioc
        (fun s hs => hC s.toNNReal ?_)) ?_
      · rw [Real.toNNReal_le_iff_le_coe]
        exact hs.2
      · rw [setLIntegral_const, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    have h3 : ∀ᵐ ω ∂P, ∫⁻ s in Ioc (0 : ℝ) T, ‖X s.toNNReal ω‖ₑ < ⊤ := by
      refine ae_lt_top ?_ (h1 ▸ h2.ne)
      exact hg.lintegral_prod_left'
    filter_upwards [h3] with ω hω
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)).2 ⟨?_, hω⟩
    have hm : Measurable (fun s : ℝ => X s.toNNReal ω) :=
      hXm'.comp (measurable_real_toNNReal.prodMk measurable_const)
    exact hm.stronglyMeasurable.aestronglyMeasurable
  · classical
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    let f : (ℝ≥0 × Ω) × ℝ → E := fun x =>
      if x ∈ OMA.P_mo_335313.D Ω T then X x.2.toNNReal x.1.2 else 0
    have hf : Measurable f := by
      refine measurable_of_restrict_of_restrict_compl (OMA.P_mo_335313.measurableSet_D 𝓕 T) ?_ ?_
      · have : (OMA.P_mo_335313.D Ω T).domRestrict f =
            Function.uncurry X ∘ (fun x : OMA.P_mo_335313.D Ω T => (x.1.2.toNNReal, x.1.1.2)) := by
          funext x
          simp [f, Set.domRestrict, x.2]
        rw [this]
        exact hXm.comp (OMA.P_mo_335313.measurable_psi 𝓕 T)
      · have : (OMA.P_mo_335313.D Ω T)ᶜ.domRestrict f = fun _ => 0 := by
          funext x
          have hx : x.1 ∉ OMA.P_mo_335313.D Ω T := x.2
          simp [f, Set.domRestrict, hx]
        rw [this]
        exact measurable_const
    have hfs : StronglyMeasurable f := hf.stronglyMeasurable
    have hI := hfs.integral_prod_right' (ν := (volume : Measure ℝ))
    have heq : (Function.uncurry fun (t : ℝ≥0) (ω : Ω) =>
        ∫ s in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), X s.toNNReal ω) =
        fun p => ∫ s, f (p, s) := by
      funext ⟨t, ω⟩
      simp only [Function.uncurry]
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo]
      congr 1
      funext s
      have hiff : s ∈ Ioo (0 : ℝ) ((min t T : ℝ≥0) : ℝ) ↔
          ((t, ω), s) ∈ OMA.P_mo_335313.D Ω T := by
        simp [OMA.P_mo_335313.D, NNReal.coe_min, lt_min_iff]
      by_cases hs : s ∈ Ioo (0 : ℝ) ((min t T : ℝ≥0) : ℝ)
      · rw [indicator_of_mem hs]
        simp only [f]
        rw [if_pos (hiff.1 hs)]
      · rw [indicator_of_notMem hs]
        simp only [f]
        rw [if_neg (fun h => hs (hiff.2 h))]
    unfold IsStronglyPredictable
    rw [heq]
    exact hI
