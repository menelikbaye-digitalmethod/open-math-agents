import OMAStatements.S_mo_224397
import Mathlib

namespace OMA.S_mo_224397

open MeasureTheory ProbabilityTheory

universe u v

private lemma chart_preserves_measure_224 {G : Type v} [Group G]
    {W X : Type u} [MeasurableSpace W] [MeasurableSpace X]
    [MulAction G W] [MulAction G X]
    {ρ : Measure W} {ν : Measure X} [IsProbabilityMeasure ν]
    {i : W → X} (hi : IsConullChart (G := G) ρ ν i) (hν : PreservesMeasure (G := G) ν) :
    PreservesMeasure (G := G) ρ := by
  obtain ⟨hi_emb, hi_mp, hi_eq⟩ := hi
  intro g
  have hmeas_g : Measurable (fun w : W => g • w) := by
    refine hi_emb.measurable_comp_iff.mp ?_
    have hcomp : i ∘ (fun w : W => g • w) = (fun x : X => g • x) ∘ i := by
      funext w; exact hi_eq g w
    rw [hcomp]
    exact (hν g).measurable.comp hi_emb.measurable
  refine ⟨hmeas_g, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas_g hA]
  have h1 : ρ ((fun w : W => g • w) ⁻¹' A) = ν (i '' ((fun w : W => g • w) ⁻¹' A)) := by
    rw [← hi_mp.map_eq, Measure.map_apply hi_emb.measurable (hi_emb.measurableSet_image.mpr (hmeas_g hA)),
      Set.preimage_image_eq _ hi_emb.injective]
  have h2 : ρ A = ν (i '' A) := by
    rw [← hi_mp.map_eq, Measure.map_apply hi_emb.measurable (hi_emb.measurableSet_image.mpr hA),
      Set.preimage_image_eq _ hi_emb.injective]
  rw [h1, h2]
  have himg_eq : i '' ((fun w : W => g • w) ⁻¹' A) = (fun x : X => g • x) ⁻¹' (i '' A) ∩ Set.range i := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, w, rfl⟩
      change g • i w ∈ i '' A
      rw [← hi_eq g w]
      exact ⟨g • w, hw, rfl⟩
    · rintro ⟨hx, w, rfl⟩
      change g • i w ∈ i '' A at hx
      rw [← hi_eq g w] at hx
      rcases hx with ⟨w', hw', hww'⟩
      have heq : w' = g • w := hi_emb.injective hww'
      exact ⟨w, by change g • w ∈ A; rw [← heq]; exact hw', rfl⟩
  rw [himg_eq]
  have hrange_compl : ν (Set.range i)ᶜ = 0 := by
    have hfull : ν (Set.range i) = 1 := by
      rw [← hi_mp.map_eq, Measure.map_apply hi_emb.measurable hi_emb.measurableSet_range,
        Set.preimage_range]
      have htot : ρ Set.univ = ν Set.univ := by
        rw [← hi_mp.map_eq, Measure.map_apply hi_emb.measurable MeasurableSet.univ, Set.preimage_univ]
      rw [htot, measure_univ]
    rw [measure_compl hi_emb.measurableSet_range (measure_ne_top ν _), measure_univ, hfull, tsub_self]
  have hnull : ν ((fun x : X => g • x) ⁻¹' (i '' A) ∩ Set.range i) =
      ν ((fun x : X => g • x) ⁻¹' (i '' A)) := by
    have hdiff : ν (((fun x : X => g • x) ⁻¹' (i '' A)) \ Set.range i) = 0 :=
      measure_mono_null (fun x hx => hx.2) hrange_compl
    have h := measure_inter_add_sdiff (μ := ν) ((fun x : X => g • x) ⁻¹' (i '' A)) hi_emb.measurableSet_range
    rw [hdiff, add_zero] at h
    exact h
  rw [hnull]
  have hpre : ν ((fun x : X => g • x) ⁻¹' (i '' A)) = ν (i '' A) := by
    rw [← Measure.map_apply (hν g).measurable (hi_emb.measurableSet_image.mpr hA), (hν g).map_eq]
  exact hpre

lemma flip_to_root_224 {G : Type v} [Group G]
    {X : Type u} [MeasurableSpace X] [MulAction G X]
    (ν : Measure X) [IsProbabilityMeasure ν] (hν : PreservesMeasure (G := G) ν)
    (hflip : HasIndependentFlip (G := G) ν) :
    HasCartesianRoot (G := G) ν := by
  obtain ⟨W, mW, aW, ρ, i, hi, s, hs_inv, hs_mp, hs_eq, r, hr, mQ, hq_meas, hqt_meas, hindep, hf_emb⟩ := hflip
  letI := mW
  letI := aW
  letI := mQ
  have hρ_prob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    have htot : ρ Set.univ = ν Set.univ := by
      rw [← hi.2.1.map_eq, Measure.map_apply hi.1.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [htot, measure_univ]
  have hρ_pres : PreservesMeasure (G := G) ρ := chart_preserves_measure_224 hi hν
  let aQ : MulAction G (Quotient r) :=
    { smul := quotientTranslate r hr
      one_smul := fun x => Quotient.inductionOn' x fun w => by
        change Quotient.mk r ((1 : G) • w) = Quotient.mk r w
        rw [one_smul]
      mul_smul := fun g h x => Quotient.inductionOn' x fun w => by
        change Quotient.mk r ((g * h) • w) = Quotient.mk r (g • (h • w))
        rw [mul_smul] }
  letI := aQ
  let q : W → Quotient r := Quotient.mk r
  let μ : Measure (Quotient r) := ρ.map q
  have hμ_prob : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hq_meas.aemeasurable
  have hμ_pres : PreservesMeasure (G := G) μ := by
    intro g
    refine ⟨hqt_meas g, ?_⟩
    change (ρ.map q).map (quotientTranslate r hr g) = ρ.map q
    rw [Measure.map_map (hqt_meas g) hq_meas]
    have hcomp : quotientTranslate r hr g ∘ q = q ∘ (fun w : W => g • w) := rfl
    rw [hcomp, ← Measure.map_map hq_meas (hρ_pres g).measurable, (hρ_pres g).map_eq]
  refine ⟨Quotient r, mQ, aQ, μ, hμ_prob, hμ_pres, W, mW, aW, ρ, i, fun w => (q w, q (s w)), hi, ?_⟩
  refine ⟨hf_emb, ?_, ?_⟩
  · refine ⟨hf_emb.measurable, ?_⟩
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hq_meas.aemeasurable
      (hq_meas.comp hs_mp.measurable).aemeasurable).mp hindep
    have hqs : ρ.map (q ∘ s) = μ := by
      rw [← Measure.map_map hq_meas hs_mp.measurable, hs_mp.map_eq]
    rw [hqs] at hprod
    exact hprod
  · intro g w
    show (q (g • w), q (s (g • w))) = (quotientTranslate r hr g (q w), quotientTranslate r hr g (q (s w)))
    rw [hs_eq g w]
    rfl

lemma root_to_flip_224 {G : Type v} [Group G]
    {X : Type u} [MeasurableSpace X] [MulAction G X]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hroot : HasCartesianRoot (G := G) ν) :
    HasIndependentFlip (G := G) ν := by
  obtain ⟨Y, mY, aY, μ, hμ_prob, hμ_pres, W, mW, aW, ρ, i, f, hi, hf⟩ := hroot
  letI := mY
  letI := aY
  letI := mW
  letI := aW
  letI := hμ_prob
  obtain ⟨hi_emb, hi_mp, hi_eq⟩ := hi
  obtain ⟨hf_emb, hf_mp, hf_eq⟩ := hf
  have hρ_prob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    have htot : ρ Set.univ = ν Set.univ := by
      rw [← hi_mp.map_eq, Measure.map_apply hi_emb.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [htot, measure_univ]
  let P : Set (Y × Y) := Set.range f ∩ Prod.swap ⁻¹' Set.range f
  have hP_meas : MeasurableSet P :=
    hf_emb.measurableSet_range.inter (measurable_swap hf_emb.measurableSet_range)
  have hrange_full : (μ.prod μ) (Set.range f) = 1 := by
    rw [← hf_mp.map_eq, Measure.map_apply hf_emb.measurable hf_emb.measurableSet_range,
      Set.preimage_range, measure_univ]
  have hrange_compl : (μ.prod μ) (Set.range f)ᶜ = 0 := by
    rw [measure_compl hf_emb.measurableSet_range (measure_ne_top _ _), measure_univ, hrange_full, tsub_self]
  have hswap_compl : (μ.prod μ) (Prod.swap ⁻¹' Set.range f)ᶜ = 0 := by
    have h1 : (Prod.swap ⁻¹' Set.range f)ᶜ = Prod.swap ⁻¹' (Set.range f)ᶜ := rfl
    rw [h1, ← Measure.map_apply measurable_swap hf_emb.measurableSet_range.compl,
      Measure.prod_swap, hrange_compl]
  have hP_compl : (μ.prod μ) Pᶜ = 0 := by
    rw [show Pᶜ = (Set.range f)ᶜ ∪ (Prod.swap ⁻¹' Set.range f)ᶜ by simp [P, Set.compl_inter]]
    exact measure_union_null hrange_compl hswap_compl
  have hP_inv : ∀ (g : G) (p : Y × Y), p ∈ P → g • p ∈ P := by
    rintro g p ⟨⟨w, rfl⟩, ⟨w', hw'⟩⟩
    refine ⟨⟨g • w, hf_eq g w⟩, ⟨g • w', ?_⟩⟩
    rw [hf_eq g w', hw']
    rfl
  let W' : Type u := { p : Y × Y // p ∈ P }
  let mW' : MeasurableSpace W' := Subtype.instMeasurableSpace
  let aW' : MulAction G W' :=
    { smul := fun g p => ⟨g • p.1, hP_inv g p.1 p.2⟩
      one_smul := fun p => Subtype.ext (one_smul G p.1)
      mul_smul := fun g h p => Subtype.ext (mul_smul g h p.1) }
  letI := mW'
  letI := aW'
  let ρ' : Measure W' := (μ.prod μ).comap Subtype.val
  have hval_emb : MeasurableEmbedding (Subtype.val : W' → Y × Y) :=
    MeasurableEmbedding.subtype_coe hP_meas
  have hval_mp : MeasurePreserving (Subtype.val : W' → Y × Y) ρ' (μ.prod μ) := by
    refine ⟨hval_emb.measurable, ?_⟩
    ext A hA
    rw [Measure.map_apply hval_emb.measurable hA, Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => hval_emb.measurableSet_image.mpr hs) _ (hval_emb.measurable hA)]
    have himg : Subtype.val '' ((Subtype.val : W' → Y × Y) ⁻¹' A) = A ∩ P := by
      ext p; simp [Set.mem_inter_iff, and_comm]
    rw [himg]
    have hdiff : (μ.prod μ) (A \ P) = 0 := measure_mono_null (fun x hx => hx.2) hP_compl
    have h := measure_inter_add_sdiff (μ := μ.prod μ) A hP_meas
    rw [hdiff, add_zero] at h
    exact h
  have hj_exists : ∀ p : W', ∃ w : W, f w = p.1 := fun p => p.2.1
  let j : W' → W := fun p => (hj_exists p).choose
  have hj_spec : ∀ p : W', f (j p) = p.1 := fun p => (hj_exists p).choose_spec
  have hj_inj : Function.Injective j := by
    intro p1 p2 h
    apply Subtype.ext
    rw [← hj_spec p1, ← hj_spec p2, h]
  have hj_meas : Measurable j := by
    refine hf_emb.measurable_comp_iff.mp ?_
    have hcomp : f ∘ j = Subtype.val := funext hj_spec
    rw [hcomp]
    exact hval_emb.measurable
  have hj_emb : MeasurableEmbedding j := by
    refine ⟨hj_inj, hj_meas, fun A hA => ?_⟩
    have h1 : MeasurableSet (Subtype.val '' A) := hval_emb.measurableSet_image.mpr hA
    have h2 : j '' A = f ⁻¹' (Subtype.val '' A) := by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, (hj_spec p).symm⟩
      · rintro ⟨p, hp, hfp⟩
        have heq : j p = w := hf_emb.injective ((hj_spec p).trans hfp)
        exact ⟨p, hp, heq⟩
    rw [h2]
    exact hf_emb.measurable h1
  have hj_mp : MeasurePreserving j ρ' ρ := by
    refine ⟨hj_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hj_meas hA]
    have h1 : ρ A = (μ.prod μ) (f '' A) := by
      rw [← hf_mp.map_eq, Measure.map_apply hf_emb.measurable (hf_emb.measurableSet_image.mpr hA),
        Set.preimage_image_eq _ hf_emb.injective]
    have h2 : ρ' (j ⁻¹' A) = (μ.prod μ) (Subtype.val '' (j ⁻¹' A)) := by
      rw [← hval_mp.map_eq, Measure.map_apply hval_emb.measurable
        (hval_emb.measurableSet_image.mpr (hj_meas hA)), Set.preimage_image_eq _ Subtype.val_injective]
    rw [h1, h2]
    have himg : Subtype.val '' (j ⁻¹' A) = f '' A ∩ P := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨j q, hq, hj_spec q⟩, q.2⟩
      · rintro ⟨⟨w, hw, rfl⟩, hp⟩
        refine ⟨⟨f w, hp⟩, ?_, rfl⟩
        change j ⟨f w, hp⟩ ∈ A
        have heq : j ⟨f w, hp⟩ = w := hf_emb.injective (hj_spec ⟨f w, hp⟩)
        rw [heq]; exact hw
    rw [himg]
    have hdiff : (μ.prod μ) (f '' A \ P) = 0 := measure_mono_null (fun x hx => hx.2) hP_compl
    have h := measure_inter_add_sdiff (μ := μ.prod μ) (f '' A) hP_meas
    rw [hdiff, add_zero] at h
    exact h
  have hj_eq : ∀ (g : G) (p : W'), j (g • p) = g • j p := by
    intro g p
    apply hf_emb.injective
    rw [hj_spec (g • p), hf_eq g (j p), hj_spec p]
    rfl
  let i' : W' → X := i ∘ j
  have hi' : IsConullChart (G := G) ρ' ν i' := by
    refine ⟨hi_emb.comp hj_emb, hi_mp.comp hj_mp, fun g p => ?_⟩
    change i (j (g • p)) = g • i (j p)
    rw [hj_eq g p, hi_eq g (j p)]
  let s : W' → W' := fun p => ⟨Prod.swap p.1, ⟨p.2.2, by simpa using p.2.1⟩⟩
  have hs_inv : Function.Involutive s := fun p => Subtype.ext (Prod.swap_swap p.1)
  have hs_meas : Measurable s :=
    (measurable_swap.comp hval_emb.measurable).subtype_mk
  have hs_mp : MeasurePreserving s ρ' ρ' := by
    refine ⟨hs_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hs_meas hA]
    have h1 : ρ' (s ⁻¹' A) = (μ.prod μ) (Subtype.val '' (s ⁻¹' A)) := by
      rw [← hval_mp.map_eq, Measure.map_apply hval_emb.measurable
        (hval_emb.measurableSet_image.mpr (hs_meas hA)), Set.preimage_image_eq _ Subtype.val_injective]
    have h2 : ρ' A = (μ.prod μ) (Subtype.val '' A) := by
      rw [← hval_mp.map_eq, Measure.map_apply hval_emb.measurable
        (hval_emb.measurableSet_image.mpr hA), Set.preimage_image_eq _ Subtype.val_injective]
    rw [h1, h2]
    have himg : Subtype.val '' (s ⁻¹' A) = Prod.swap ⁻¹' (Subtype.val '' A) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨s q, hq, rfl⟩
      · rintro ⟨q, hq, hqp⟩
        have hpP : p ∈ P := by
          have h1 : Prod.swap p = q.1 := hqp.symm
          have h2 : p = Prod.swap q.1 := by rw [← Prod.swap_swap p, h1]
          rw [h2]
          exact ⟨q.2.2, by simpa using q.2.1⟩
        refine ⟨⟨p, hpP⟩, ?_, rfl⟩
        change s ⟨p, hpP⟩ ∈ A
        have heq : s ⟨p, hpP⟩ = q := Subtype.ext hqp.symm
        rw [heq]; exact hq
    rw [himg, ← Measure.map_apply measurable_swap (hval_emb.measurableSet_image.mpr hA),
      Measure.prod_swap]
  have hs_eq : ∀ (g : G) (p : W'), s (g • p) = g • s p := fun g p => Subtype.ext rfl
  let r : Setoid W' := Setoid.ker (fun p : W' => p.1.1)
  have hr : ∀ (g : G) ⦃x y : W'⦄, r x y → r (g • x) (g • y) := by
    intro g x y hxy
    change x.1.1 = y.1.1 at hxy
    change g • x.1.1 = g • y.1.1
    rw [hxy]
  let π : Quotient r → Y := Quotient.lift (fun p : W' => p.1.1) (fun _ _ h => h)
  have hπ_inj : Function.Injective π := by
    intro a b hab
    refine Quotient.inductionOn₂' a b (fun x y h => Quotient.sound h) hab
  let mQ : MeasurableSpace (Quotient r) := MeasurableSpace.comap π mY
  letI := mQ
  let q : W' → Quotient r := Quotient.mk r
  have hπ_meas : Measurable π := comap_measurable π
  have hq_meas : Measurable q := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]
    exact (measurable_fst.comp hval_emb.measurable).comap_le
  have hqt_meas : ∀ g : G, Measurable (quotientTranslate r hr g) := by
    intro g
    rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]
    have hcomp : π ∘ quotientTranslate r hr g = (fun y : Y => g • y) ∘ π := by
      funext a
      refine Quotient.inductionOn' a fun p => rfl
    rw [hcomp]
    exact ((hμ_pres g).measurable.comp hπ_meas).comap_le
  have hindep : IndepFun q (q ∘ s) ρ' := by
    have hind_Y : IndepFun (Prod.fst ∘ (Subtype.val : W' → Y × Y))
        (Prod.snd ∘ (Subtype.val : W' → Y × Y)) ρ' := by
      rw [indepFun_iff_map_prod_eq_prod_map_map
        (measurable_fst.comp hval_emb.measurable).aemeasurable
        (measurable_snd.comp hval_emb.measurable).aemeasurable]
      have h1 : ρ'.map (fun p : W' => ((Prod.fst ∘ Subtype.val) p, (Prod.snd ∘ Subtype.val) p)) =
          μ.prod μ := hval_mp.map_eq
      have h2 : ρ'.map (Prod.fst ∘ (Subtype.val : W' → Y × Y)) = μ := by
        rw [← Measure.map_map measurable_fst hval_emb.measurable, hval_mp.map_eq,
          Measure.map_fst_prod, measure_univ, one_smul]
      have h3 : ρ'.map (Prod.snd ∘ (Subtype.val : W' → Y × Y)) = μ := by
        rw [← Measure.map_map measurable_snd hval_emb.measurable, hval_mp.map_eq,
          Measure.map_snd_prod, measure_univ, one_smul]
      rw [h1, h2, h3]
    rw [IndepFun_iff_Indep] at hind_Y ⊢
    have hcom1 : MeasurableSpace.comap q mQ =
        MeasurableSpace.comap (Prod.fst ∘ (Subtype.val : W' → Y × Y)) mY := by
      rw [MeasurableSpace.comap_comp]; rfl
    have hcom2 : MeasurableSpace.comap (q ∘ s) mQ =
        MeasurableSpace.comap (Prod.snd ∘ (Subtype.val : W' → Y × Y)) mY := by
      rw [MeasurableSpace.comap_comp]; rfl
    rw [hcom1, hcom2]
    exact hind_Y
  have hf'_emb : MeasurableEmbedding (fun p : W' => (q p, q (s p))) := by
    have hinj : Function.Injective (fun p : W' => (q p, q (s p))) := by
      intro p1 p2 h
      apply Subtype.val_injective
      have := congrArg (Prod.map π π) h
      exact this
    have hmeas : Measurable (fun p : W' => (q p, q (s p))) :=
      hq_meas.prodMk (hq_meas.comp hs_meas)
    refine ⟨hinj, hmeas, fun A hA => ?_⟩
    have himg_eq : (fun p : W' => (q p, q (s p))) '' A =
        (Prod.map π π) ⁻¹' (Subtype.val '' A) := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, hpz⟩
        have heq : (q p, q (s p)) = z := (hπ_inj.prodMap hπ_inj) hpz
        exact ⟨p, hp, heq⟩
    rw [himg_eq]
    exact (hπ_meas.prodMap hπ_meas) (hval_emb.measurableSet_image.mpr hA)
  exact ⟨W', mW', aW', ρ', i', hi', s, hs_inv, hs_mp, hs_eq, r, hr, mQ,
    hq_meas, hqt_meas, hindep, hf'_emb⟩

end OMA.S_mo_224397

theorem OMA.solution : type_of% @OMA.S_mo_224397.main := by
  intro G _ _ X _ _ ν _ hν
  exact ⟨OMA.S_mo_224397.root_to_flip_224 ν, OMA.S_mo_224397.flip_to_root_224 ν hν⟩
