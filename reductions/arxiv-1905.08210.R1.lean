import OMAStatements.S_arxiv_1905_08210

-- Reduction arxiv-1905.08210.R1 of Inequalities for doubly nonnegative functions
-- Credit: @Corcholog
-- Proves the conjecture for all graphs with at most 2 edges (empty, K2, P3, 2K2 on arbitrary n)
-- using measure-preserving coordinate projections, Fubini, and the variance inequality,
-- and splits graphs with at least 3 edges into n <= 5 (H1) and n >= 6 (H2).

open MeasureTheory
open scoped Classical

namespace OMA.R_arxiv_1905_08210_R1

private lemma volume_unitInterval_univ : (volume (Set.univ : Set unitInterval)) = 1 := by
  change Measure.comap (Subtype.val : unitInterval → ℝ) volume Set.univ = 1
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
  simp [Real.volume_Icc]

private lemma isProb_unitInterval : IsProbabilityMeasure (volume : Measure unitInterval) :=
  ⟨volume_unitInterval_univ⟩

private lemma mp_proj {n k : ℕ} (ι : Fin k → Fin n) (hι : Function.Injective ι) :
    MeasurePreserving (fun (x : Fin n → unitInterval) (j : Fin k) => x (ι j))
      (volume : Measure (Fin n → unitInterval))
      (volume : Measure (Fin k → unitInterval)) := by
  haveI : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  let p : Fin n → Prop := fun i => ∃ j, ι j = i
  have h1 :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => (volume : Measure unitInterval)) p
  have h2 : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : {i // p i} => (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : {i // ¬ p i} => (volume : Measure unitInterval)))
      (Measure.pi fun _ : {i // p i} => (volume : Measure unitInterval)) :=
    measurePreserving_fst
  let eι : Fin k ≃ {i // p i} :=
    Equiv.ofBijective (fun j => ⟨ι j, ⟨j, rfl⟩⟩)
      ⟨fun a b h => hι (Subtype.ext_iff.mp h), fun ⟨_, j, hj⟩ => ⟨j, Subtype.ext hj⟩⟩
  have h3 :=
    measurePreserving_piCongrLeft (fun _ => (volume : Measure unitInterval)) eι.symm
  have hcomp := (h3.comp h2).comp h1
  convert hcomp using 1
  all_goals try rfl
  funext x j
  simp [eι, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
    MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rfl

private lemma integrable_g (g : unitInterval → unitInterval → ℝ)
    (hmeas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x y, |g x y| ≤ M) :
    Integrable (fun p : unitInterval × unitInterval => g p.1 p.2) volume := by
  haveI : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  rcases hbdd with ⟨M, hM⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable M (Filter.Eventually.of_forall ?_)
  intro p
  simpa [Real.norm_eq_abs] using hM p.1 p.2

private lemma card_zero {n : ℕ} (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ)
    (h0 : (OMA.S_arxiv_1905_08210.edgePairs G).card = 0) :
    OMA.S_arxiv_1905_08210.nrm g ^ (OMA.S_arxiv_1905_08210.edgePairs G).card ≤
      OMA.S_arxiv_1905_08210.t G g := by
  haveI : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  rw [h0, pow_zero]
  have hempty : OMA.S_arxiv_1905_08210.edgePairs G = ∅ := Finset.card_eq_zero.mp h0
  simp [OMA.S_arxiv_1905_08210.t, hempty]

private lemma card_one {n : ℕ} (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ)
    (hmeas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2))
    (h1 : (OMA.S_arxiv_1905_08210.edgePairs G).card = 1) :
    OMA.S_arxiv_1905_08210.nrm g ^ (OMA.S_arxiv_1905_08210.edgePairs G).card ≤
      OMA.S_arxiv_1905_08210.t G g := by
  haveI : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  rcases Finset.card_eq_one.mp h1 with ⟨e, he⟩
  have hmem : e ∈ OMA.S_arxiv_1905_08210.edgePairs G := by rw [he]; simp
  have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp hmem).2.1
  rw [h1, pow_one]
  let ι : Fin 2 → Fin n := ![e.1, e.2]
  have hι : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
    · exact absurd hab hne
    · exact absurd hab.symm hne
  have hmp2 : MeasurePreserving (fun x : Fin n → unitInterval => (x e.1, x e.2))
      (volume : Measure (Fin n → unitInterval))
      (volume : Measure (unitInterval × unitInterval)) := by
    have hcomp := (MeasureTheory.volume_preserving_finTwoArrow unitInterval).comp (mp_proj ι hι)
    convert hcomp using 1
    funext x
    rfl
  have ht : OMA.S_arxiv_1905_08210.t G g = OMA.S_arxiv_1905_08210.nrm g := by
    unfold OMA.S_arxiv_1905_08210.t OMA.S_arxiv_1905_08210.nrm
    simp_rw [he, Finset.prod_singleton]
    rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable hmeas.aestronglyMeasurable]
  linarith

private lemma integral_p3 (g : unitInterval → unitInterval → ℝ)
    (hmeas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x y, |g x y| ≤ M) :
    OMA.S_arxiv_1905_08210.nrm g ^ 2 ≤
      ∫ y : Fin 3 → unitInterval, g (y 0) (y 1) * g (y 0) (y 2) := by
  haveI : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  have hint_g : Integrable (fun p : unitInterval × unitInterval => g p.1 p.2) volume :=
    integrable_g g hmeas hbdd
  rcases hbdd with ⟨M, hM⟩
  let d : unitInterval → ℝ := fun a => ∫ u : unitInterval, g a u
  have hd_meas : AEStronglyMeasurable d volume :=
    hint_g.aestronglyMeasurable.integral_prod_right'
  have hd_bdd : ∀ a, |d a| ≤ max M 0 := by
    intro a
    have h1 : ‖∫ u : unitInterval, g a u‖ ≤ ∫ u : unitInterval, ‖g a u‖ :=
      norm_integral_le_integral_norm _
    have h2 : ∫ u : unitInterval, ‖g a u‖ ≤ ∫ _u : unitInterval, max M 0 := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [Real.norm_eq_abs]
      exact (hM a u).trans (le_max_left M 0)
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at h2
    rw [← Real.norm_eq_abs]
    exact h1.trans h2
  have hd_int : Integrable d volume := by
    refine Integrable.of_bound hd_meas (max M 0) (Filter.Eventually.of_forall fun a => ?_)
    simpa [Real.norm_eq_abs] using hd_bdd a
  have hd2_int : Integrable (fun a => d a ^ 2) volume := by
    refine Integrable.of_bound (hd_meas.pow 2) (max M 0 ^ 2) (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd a) 2
  have hnrm : OMA.S_arxiv_1905_08210.nrm g = ∫ a : unitInterval, d a := by
    unfold OMA.S_arxiv_1905_08210.nrm
    exact integral_prod _ hint_g
  have hvar : 0 ≤ ∫ a : unitInterval, (d a - OMA.S_arxiv_1905_08210.nrm g) ^ 2 :=
    integral_nonneg (fun a => sq_nonneg _)
  have hexp : ∫ a : unitInterval, (d a - OMA.S_arxiv_1905_08210.nrm g) ^ 2 =
      (∫ a : unitInterval, d a ^ 2) - OMA.S_arxiv_1905_08210.nrm g ^ 2 := by
    have hsub : ∀ a, (d a - OMA.S_arxiv_1905_08210.nrm g) ^ 2 =
        d a ^ 2 - 2 * OMA.S_arxiv_1905_08210.nrm g * d a + OMA.S_arxiv_1905_08210.nrm g ^ 2 := by
      intro a; ring
    simp_rw [hsub]
    have hmul_int : Integrable (fun a => 2 * OMA.S_arxiv_1905_08210.nrm g * d a) volume :=
      hd_int.const_mul (2 * OMA.S_arxiv_1905_08210.nrm g)
    have hsub_int : Integrable (fun a => d a ^ 2 - 2 * OMA.S_arxiv_1905_08210.nrm g * d a) volume :=
      hd2_int.sub hmul_int
    rw [integral_add hsub_int (integrable_const _),
      integral_sub hd2_int hmul_int,
      integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul, ← hnrm]
    ring
  have hsq : OMA.S_arxiv_1905_08210.nrm g ^ 2 ≤ ∫ a : unitInterval, d a ^ 2 := by linarith
  have hmp3 : MeasurePreserving
      (fun y : Fin 3 → unitInterval => (y 0, (y 1, y 2)))
      (volume : Measure (Fin 3 → unitInterval))
      ((volume : Measure unitInterval).prod (volume : Measure (unitInterval × unitInterval))) := by
    have h1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => unitInterval) 0
    have h2 := (MeasurePreserving.id (volume : Measure unitInterval)).prod
      (MeasureTheory.volume_preserving_finTwoArrow unitInterval)
    convert h2.comp h1 using 1
    · rfl
    · funext y; rfl
  have hmeas3a : Measurable (fun p : unitInterval × (unitInterval × unitInterval) => g p.1 p.2.1) :=
    hmeas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hmeas3b : Measurable (fun p : unitInterval × (unitInterval × unitInterval) => g p.1 p.2.2) :=
    hmeas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hmeas3 : Measurable (fun p : unitInterval × (unitInterval × unitInterval) =>
      g p.1 p.2.1 * g p.1 p.2.2) := hmeas3a.mul hmeas3b
  have hint3 : Integrable (fun p : unitInterval × (unitInterval × unitInterval) =>
      g p.1 p.2.1 * g p.1 p.2.2)
      ((volume : Measure unitInterval).prod (volume : Measure (unitInterval × unitInterval))) := by
    refine Integrable.of_bound hmeas3.aestronglyMeasurable (max M 0 ^ 2)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul ((hM _ _).trans (le_max_left _ _)) ((hM _ _).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have heq : (∫ y : Fin 3 → unitInterval, g (y 0) (y 1) * g (y 0) (y 2)) =
      ∫ a : unitInterval, d a ^ 2 := by
    have hpull : (∫ y : Fin 3 → unitInterval, g (y 0) (y 1) * g (y 0) (y 2)) =
        ∫ p : unitInterval × (unitInterval × unitInterval), g p.1 p.2.1 * g p.1 p.2.2
          ∂((volume : Measure unitInterval).prod (volume : Measure (unitInterval × unitInterval))) := by
      rw [← hmp3.map_eq, integral_map hmp3.measurable.aemeasurable hmeas3.aestronglyMeasurable]
    rw [hpull, integral_prod _ hint3]
    congr 1; funext a
    change (∫ p : unitInterval × unitInterval, g a p.1 * g a p.2 ∂(volume.prod volume)) = d a ^ 2
    rw [integral_prod_mul (f := fun u => g a u) (g := fun w => g a w), sq]
  linarith

private lemma integral_2k2 (g : unitInterval → unitInterval → ℝ)
    (hmeas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2)) :
    OMA.S_arxiv_1905_08210.nrm g ^ 2 ≤
      ∫ y : Fin 4 → unitInterval, g (y 0) (y 1) * g (y 2) (y 3) := by
  haveI : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  have hmp4 : MeasurePreserving
      (fun y : Fin 4 → unitInterval => ((y 0, y 1), (y 2, y 3)))
      (volume : Measure (Fin 4 → unitInterval))
      ((volume : Measure (unitInterval × unitInterval)).prod
        (volume : Measure (unitInterval × unitInterval))) := by
    let p : Fin 4 → Prop := fun i => i = 0 ∨ i = 1
    let e1 := Equiv.piEquivPiSubtypeProd p (fun _ => unitInterval)
    have h1 : MeasurePreserving e1 volume volume :=
      measurePreserving_piEquivPiSubtypeProd (fun _ => (volume : Measure unitInterval)) p
    let eA : Fin 2 ≃ {i : Fin 4 // p i} :=
      Equiv.ofBijective (fun j => match j with | 0 => ⟨0, Or.inl rfl⟩ | 1 => ⟨1, Or.inr rfl⟩)
        ⟨fun a b h => by fin_cases a <;> fin_cases b <;> simp at h ⊢,
         fun ⟨i, hi⟩ => by
           rcases hi with rfl | rfl
           · exact ⟨0, rfl⟩
           · exact ⟨1, rfl⟩⟩
    let eB : Fin 2 ≃ {i : Fin 4 // ¬ p i} :=
      Equiv.ofBijective (fun j => match j with
        | 0 => ⟨2, by simp [p]⟩
        | 1 => ⟨3, by simp [p]⟩)
        ⟨fun a b h => by fin_cases a <;> fin_cases b <;> simp at h ⊢,
         fun ⟨i, hi⟩ => by
           fin_cases i <;> simp [p] at hi
           · exact ⟨0, rfl⟩
           · exact ⟨1, rfl⟩⟩
    have hA := (MeasureTheory.volume_preserving_finTwoArrow unitInterval).comp
      (measurePreserving_piCongrLeft (fun _ => (volume : Measure unitInterval)) eA.symm)
    have hB := (MeasureTheory.volume_preserving_finTwoArrow unitInterval).comp
      (measurePreserving_piCongrLeft (fun _ => (volume : Measure unitInterval)) eB.symm)
    convert (hA.prod hB).comp h1 using 1
    funext y
    simp [e1, eA, eB, MeasurableEquiv.finTwoArrow, Equiv.piEquivPiSubtypeProd,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have hmeas4a : Measurable (fun p : (unitInterval × unitInterval) × (unitInterval × unitInterval) =>
      g p.1.1 p.1.2) := hmeas.comp measurable_fst
  have hmeas4b : Measurable (fun p : (unitInterval × unitInterval) × (unitInterval × unitInterval) =>
      g p.2.1 p.2.2) := hmeas.comp measurable_snd
  have hmeas4 : Measurable (fun p : (unitInterval × unitInterval) × (unitInterval × unitInterval) =>
      g p.1.1 p.1.2 * g p.2.1 p.2.2) := hmeas4a.mul hmeas4b
  have heq : (∫ y : Fin 4 → unitInterval, g (y 0) (y 1) * g (y 2) (y 3)) =
      OMA.S_arxiv_1905_08210.nrm g ^ 2 := by
    have hpull : (∫ y : Fin 4 → unitInterval, g (y 0) (y 1) * g (y 2) (y 3)) =
        ∫ p : (unitInterval × unitInterval) × (unitInterval × unitInterval),
          g p.1.1 p.1.2 * g p.2.1 p.2.2 ∂(volume.prod volume) := by
      rw [← hmp4.map_eq, integral_map hmp4.measurable.aemeasurable hmeas4.aestronglyMeasurable]
    rw [hpull, integral_prod_mul (f := fun p : unitInterval × unitInterval => g p.1 p.2)
      (g := fun q : unitInterval × unitInterval => g q.1 q.2), sq]
    rfl
  linarith

private lemma card_two {n : ℕ} (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ)
    (hmeas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2))
    (hsym : ∀ x y, g x y = g y x)
    (hbdd : ∃ M : ℝ, ∀ x y, |g x y| ≤ M)
    (h2 : (OMA.S_arxiv_1905_08210.edgePairs G).card = 2) :
    OMA.S_arxiv_1905_08210.nrm g ^ (OMA.S_arxiv_1905_08210.edgePairs G).card ≤
      OMA.S_arxiv_1905_08210.t G g := by
  haveI : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  rcases Finset.card_eq_two.mp h2 with ⟨e1, e2, hne_e, heq_set⟩
  have hm1 : e1 ∈ OMA.S_arxiv_1905_08210.edgePairs G := by rw [heq_set]; simp
  have hm2 : e2 ∈ OMA.S_arxiv_1905_08210.edgePairs G := by rw [heq_set]; simp
  have hlt1 : e1.1 < e1.2 := (Finset.mem_filter.mp hm1).2.1
  have hlt2 : e2.1 < e2.2 := (Finset.mem_filter.mp hm2).2.1
  have hne1 : e1.1 ≠ e1.2 := ne_of_lt hlt1
  have hne2 : e2.1 ≠ e2.2 := ne_of_lt hlt2
  rw [h2]
  have ht_eq : OMA.S_arxiv_1905_08210.t G g =
      ∫ x : Fin n → unitInterval, g (x e1.1) (x e1.2) * g (x e2.1) (x e2.2) := by
    unfold OMA.S_arxiv_1905_08210.t
    simp_rw [heq_set, Finset.prod_pair hne_e]
  rw [ht_eq]
  have hmeas3a : Measurable (fun y : Fin 3 → unitInterval => g (y 0) (y 1)) :=
    hmeas.comp (Measurable.prodMk (f := fun y : Fin 3 → unitInterval => y 0)
      (g := fun y : Fin 3 → unitInterval => y 1) (measurable_pi_apply 0) (measurable_pi_apply 1))
  have hmeas3b : Measurable (fun y : Fin 3 → unitInterval => g (y 0) (y 2)) :=
    hmeas.comp (Measurable.prodMk (f := fun y : Fin 3 → unitInterval => y 0)
      (g := fun y : Fin 3 → unitInterval => y 2) (measurable_pi_apply 0) (measurable_pi_apply 2))
  have hmeas3 : Measurable (fun y : Fin 3 → unitInterval => g (y 0) (y 1) * g (y 0) (y 2)) :=
    hmeas3a.mul hmeas3b
  have hmeas4a : Measurable (fun y : Fin 4 → unitInterval => g (y 0) (y 1)) :=
    hmeas.comp (Measurable.prodMk (f := fun y : Fin 4 → unitInterval => y 0)
      (g := fun y : Fin 4 → unitInterval => y 1) (measurable_pi_apply 0) (measurable_pi_apply 1))
  have hmeas4b : Measurable (fun y : Fin 4 → unitInterval => g (y 2) (y 3)) :=
    hmeas.comp (Measurable.prodMk (f := fun y : Fin 4 → unitInterval => y 2)
      (g := fun y : Fin 4 → unitInterval => y 3) (measurable_pi_apply 2) (measurable_pi_apply 3))
  have hmeas4 : Measurable (fun y : Fin 4 → unitInterval => g (y 0) (y 1) * g (y 2) (y 3)) :=
    hmeas4a.mul hmeas4b
  by_cases h11 : e1.1 = e2.1
  · have h22 : e1.2 ≠ e2.2 := fun h => hne_e (Prod.ext h11 h)
    let ι : Fin 3 → Fin n := ![e1.1, e1.2, e2.2]
    have hι : Function.Injective ι := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
      · exact absurd hab hne1
      · exact absurd (h11.symm.trans hab) hne2
      · exact absurd hab.symm hne1
      · exact absurd hab h22
      · exact absurd (h11.symm.trans hab.symm) hne2
      · exact absurd hab.symm h22
    have hmp := mp_proj ι hι
    have hcongr : (∫ x : Fin n → unitInterval, g (x e1.1) (x e1.2) * g (x e2.1) (x e2.2)) =
        ∫ y : Fin 3 → unitInterval, g (y 0) (y 1) * g (y 0) (y 2) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas3.aestronglyMeasurable]
      congr 1; funext x; simp [ι, h11]
    rw [hcongr]
    exact integral_p3 g hmeas hbdd
  · by_cases h12 : e1.1 = e2.2
    · have h21 : e1.2 ≠ e2.1 := fun h => lt_asymm hlt1 (h ▸ h12 ▸ hlt2)
      let ι : Fin 3 → Fin n := ![e1.1, e1.2, e2.1]
      have hι : Function.Injective ι := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
        · exact absurd hab hne1
        · exact absurd (hab.symm.trans h12) hne2
        · exact absurd hab.symm hne1
        · exact absurd hab h21
        · exact absurd (hab.trans h12) hne2
        · exact absurd hab.symm h21
      have hmp := mp_proj ι hι
      have hcongr : (∫ x : Fin n → unitInterval, g (x e1.1) (x e1.2) * g (x e2.1) (x e2.2)) =
          ∫ y : Fin 3 → unitInterval, g (y 0) (y 1) * g (y 0) (y 2) := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas3.aestronglyMeasurable]
        congr 1; funext x; simp [ι, h12, hsym (x e2.1) (x e2.2)]
      rw [hcongr]
      exact integral_p3 g hmeas hbdd
    · by_cases h21 : e1.2 = e2.1
      · have h12' : e1.1 ≠ e2.2 := h12
        let ι : Fin 3 → Fin n := ![e1.2, e1.1, e2.2]
        have hι : Function.Injective ι := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
          · exact absurd hab.symm hne1
          · exact absurd (h21.symm.trans hab) hne2
          · exact absurd hab hne1
          · exact absurd hab h12'
          · exact absurd (h21.symm.trans hab.symm) hne2
          · exact absurd hab.symm h12'
        have hmp := mp_proj ι hι
        have hcongr : (∫ x : Fin n → unitInterval, g (x e1.1) (x e1.2) * g (x e2.1) (x e2.2)) =
            ∫ y : Fin 3 → unitInterval, g (y 0) (y 1) * g (y 0) (y 2) := by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas3.aestronglyMeasurable]
          congr 1; funext x; simp [ι, h21, hsym (x e1.1) (x e2.1)]
        rw [hcongr]
        exact integral_p3 g hmeas hbdd
      · by_cases h22 : e1.2 = e2.2
        · let ι : Fin 3 → Fin n := ![e1.2, e1.1, e2.1]
          have hι : Function.Injective ι := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
            · exact absurd hab.symm hne1
            · exact absurd (hab.symm.trans h22) hne2
            · exact absurd hab hne1
            · exact absurd hab h11
            · exact absurd (hab.trans h22) hne2
            · exact absurd hab.symm h11
          have hmp := mp_proj ι hι
          have hcongr : (∫ x : Fin n → unitInterval, g (x e1.1) (x e1.2) * g (x e2.1) (x e2.2)) =
              ∫ y : Fin 3 → unitInterval, g (y 0) (y 1) * g (y 0) (y 2) := by
            rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas3.aestronglyMeasurable]
            congr 1; funext x
            simp [ι, h22, hsym (x e1.1) (x e2.2), hsym (x e2.1) (x e2.2)]
          rw [hcongr]
          exact integral_p3 g hmeas hbdd
        · let ι : Fin 4 → Fin n := ![e1.1, e1.2, e2.1, e2.2]
          have hι : Function.Injective ι := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
            · exact absurd hab hne1
            · exact absurd hab h11
            · exact absurd hab h12
            · exact absurd hab.symm hne1
            · exact absurd hab h21
            · exact absurd hab h22
            · exact absurd hab.symm h11
            · exact absurd hab.symm h21
            · exact absurd hab hne2
            · exact absurd hab.symm h12
            · exact absurd hab.symm h22
            · exact absurd hab.symm hne2
          have hmp := mp_proj ι hι
          have hcongr : (∫ x : Fin n → unitInterval, g (x e1.1) (x e1.2) * g (x e2.1) (x e2.2)) =
              ∫ y : Fin 4 → unitInterval, g (y 0) (y 1) * g (y 2) (y 3) := by
            rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas4.aestronglyMeasurable]
            congr 1
          rw [hcongr]
          exact integral_2k2 g hmeas

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ),
    n ≤ 5 → 3 ≤ (OMA.S_arxiv_1905_08210.edgePairs G).card →
    Measurable (fun p : unitInterval × unitInterval => g p.1 p.2) →
    (∀ x y, 0 ≤ g x y) → (∀ x y, g x y = g y x) →
    (∃ M : ℝ, ∀ x y, |g x y| ≤ M) →
    OMA.S_arxiv_1905_08210.NonnegSpectrum g →
    OMA.S_arxiv_1905_08210.nrm g ^ (OMA.S_arxiv_1905_08210.edgePairs G).card ≤
      OMA.S_arxiv_1905_08210.t G g

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ),
    6 ≤ n → 3 ≤ (OMA.S_arxiv_1905_08210.edgePairs G).card →
    Measurable (fun p : unitInterval × unitInterval => g p.1 p.2) →
    (∀ x y, 0 ≤ g x y) → (∀ x y, g x y = g y x) →
    (∃ M : ℝ, ∀ x y, |g x y| ≤ M) →
    OMA.S_arxiv_1905_08210.NonnegSpectrum g →
    OMA.S_arxiv_1905_08210.nrm g ^ (OMA.S_arxiv_1905_08210.edgePairs G).card ≤
      OMA.S_arxiv_1905_08210.t G g

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_08210.main := by
  intro h1 h2 n G g hmeas hnn hsym hbdd hspec
  by_cases hc0 : (OMA.S_arxiv_1905_08210.edgePairs G).card = 0
  · exact card_zero G g hc0
  · by_cases hc1 : (OMA.S_arxiv_1905_08210.edgePairs G).card = 1
    · exact card_one G g hmeas hc1
    · by_cases hc2 : (OMA.S_arxiv_1905_08210.edgePairs G).card = 2
      · exact card_two G g hmeas hsym hbdd hc2
      · have hc3 : 3 ≤ (OMA.S_arxiv_1905_08210.edgePairs G).card := by omega
        by_cases hn : n ≤ 5
        · exact h1 n G g hn hc3 hmeas hnn hsym hbdd hspec
        · exact h2 n G g (by omega) hc3 hmeas hnn hsym hbdd hspec

end OMA.R_arxiv_1905_08210_R1
