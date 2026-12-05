import OMAStatements.S_mo_312334

open MeasureTheory
open scoped ENNReal NNReal

namespace WassersteinGap

open OMA.S_mo_312334

lemma bound {X : Type} [MetricSpace X] [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (J : Measure (X × X)) [IsProbabilityMeasure J] (K : ℝ≥0) (f : X × X → ℝ)
    (h : LipschitzWith K f) (hP : Integrable f (P.prod Q)) (hJ : Integrable f J) :
    ENNReal.ofReal (meanGap P Q J f) ≤ K * W₁ (P.prod Q) J := by
  have hcost (π : {π : Measure ((X × X) × (X × X)) // IsCoupling (P.prod Q) J π}) :
      ENNReal.ofReal (meanGap P Q J f) ≤ (K : ℝ≥0∞) *
        ∫⁻ x, edist x.1 x.2 ∂π.val := by
    have h₁ : MeasurePreserving Prod.fst π.val (P.prod Q) := ⟨measurable_fst, π.property.1⟩
    have h₂ : MeasurePreserving Prod.snd π.val J := ⟨measurable_snd, π.property.2⟩
    have e₁ : (∫ x, f x ∂P.prod Q) = ∫ x, f x.1 ∂π.val := by
      have hf : AEStronglyMeasurable f (Measure.map Prod.fst π.val) :=
        h₁.map_eq.symm ▸ hP.aestronglyMeasurable
      exact (congrArg (fun μ : Measure (X × X) ↦ ∫ x, f x ∂μ) h₁.map_eq.symm).trans
        (integral_map measurable_fst.aemeasurable hf)
    have e₂ : (∫ x, f x ∂J) = ∫ x, f x.2 ∂π.val := by
      have hf : AEStronglyMeasurable f (Measure.map Prod.snd π.val) :=
        h₂.map_eq.symm ▸ hJ.aestronglyMeasurable
      exact (congrArg (fun μ : Measure (X × X) ↦ ∫ x, f x ∂μ) h₂.map_eq.symm).trans
        (integral_map measurable_snd.aemeasurable hf)
    calc
      _ = edist (∫ x, f x.1 ∂π.val) (∫ x, f x.2 ∂π.val) := by
        rw [meanGap, e₁, e₂, edist_dist, Real.dist_eq]
      _ ≤ ∫⁻ x, edist (f x.1) (f x.2) ∂π.val :=
        edist_integral_le_lintegral_edist (h₁.integrable_comp_of_integrable hP)
          (h₂.integrable_comp_of_integrable hJ)
      _ ≤ ∫⁻ x, (K : ℝ≥0∞) * edist x.1 x.2 ∂π.val :=
        lintegral_mono fun x ↦ h x.1 x.2
      _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
  by_cases hK : K = 0
  · have hπ : IsCoupling (P.prod Q) J ((P.prod Q).prod J) :=
      ⟨measurePreserving_fst.map_eq, measurePreserving_snd.map_eq⟩
    simpa [hK] using hcost ⟨_, hπ⟩
  · unfold W₁
    rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast hK) ENNReal.coe_ne_top]
    exact le_iInf hcost

lemma selfZero {X : Type} [MetricSpace X] [MeasurableSpace X] (P : Measure X) :
    W₁ P P = 0 := by
  let d : X → X × X := fun x ↦ (x, x)
  have hd : Measurable d := measurable_id.prodMk measurable_id
  have hcoupling : IsCoupling P P (Measure.map d P) := by
    constructor
    · rw [Measure.map_map measurable_fst hd]
      exact Measure.map_id
    · rw [Measure.map_map measurable_snd hd]
      exact Measure.map_id
  refine le_antisymm ((iInf_le _ ⟨_, hcoupling⟩).trans ?_) bot_le
  simpa [d] using lintegral_map_le (μ := P) (fun p : X × X ↦ edist p.1 p.2) d

noncomputable def twoPoint (a b : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b

instance (a b : ℝ) : IsProbabilityMeasure (twoPoint a b) where
  measure_univ := by
    simp [twoPoint]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]

noncomputable def diagonal (t : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (fun x ↦ (x, x)) (twoPoint 0 t)

lemma diagonalCoupling (t : ℝ) : IsCoupling (twoPoint 0 t) (twoPoint 0 t) (diagonal t) := by
  have hm : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  unfold diagonal
  constructor
  · rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id

lemma integrableTwoPoint {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : Y → ℝ) (a b : Y) :
    Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b) := by
  apply Integrable.add_measure
  all_goals exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma integralTwoPoint {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : Y → ℝ) (a b : Y) :
    (∫ x, f x ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b)) =
      (f a + f b) / 2 := by
  rw [integral_add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp))]
  simp [integral_smul_measure, ENNReal.toReal_inv]
  ring

lemma diagonalIntegral (t : ℝ) :
    (∫ p : ℝ × ℝ, dist p.1 p.2 ∂diagonal t) = 0 := by
  rw [diagonal, integral_map]
  · simp
  · exact (measurable_id.prodMk measurable_id).aemeasurable
  · exact (continuous_fst.dist continuous_snd).aestronglyMeasurable

lemma diagonalIntegrable (t : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ dist p.1 p.2) (diagonal t) := by
  have hm : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  rw [diagonal, integrable_map_measure (by fun_prop) hm.aemeasurable]
  simp [Function.comp_def]

lemma prodIntegrable (t : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ dist p.1 p.2) ((twoPoint 0 t).prod (twoPoint 0 t)) := by
  have hi (a : ℝ) : Integrable (fun p : ℝ × ℝ ↦ dist p.1 p.2)
      ((Measure.dirac a).prod (twoPoint 0 t)) := by
    rw [Measure.dirac_prod, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact integrableTwoPoint _ _ _
  rw [show twoPoint 0 t = (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac t from rfl, Measure.add_prod]
  simp_rw [Measure.prod_smul_left]
  exact ((hi 0).smul_measure (by simp)).add_measure ((hi t).smul_measure (by simp))

lemma prodIntegral (t : ℝ) (ht : 0 ≤ t) :
    (∫ p : ℝ × ℝ, dist p.1 p.2 ∂(twoPoint 0 t).prod (twoPoint 0 t)) = t / 2 := by
  rw [integral_prod _ (prodIntegrable t)]
  have hi (x : ℝ) : (∫ y, dist x y ∂twoPoint 0 t) = (dist x 0 + dist x t) / 2 :=
    integralTwoPoint _ _ _
  simp_rw [hi]
  rw [twoPoint, integralTwoPoint]
  simp [Real.dist_eq, abs_of_nonneg ht]

lemma distLipschitz : LipschitzWith 2 (fun p : ℝ × ℝ ↦ dist p.1 p.2) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h₁ : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have h₂ : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  calc
    _ ≤ dist x.1 y.1 + dist x.2 y.2 := dist_dist_dist_le x.1 x.2 y.1 y.2
    _ ≤ _ := by push_cast; linarith

end WassersteinGap

open OMA.S_mo_312334 WassersteinGap

theorem OMA.solution : type_of% @OMA.S_mo_312334.main := by
  constructor
  · intro X _ _ _ P Q _ _ J hc hne K f hf hP hJ
    have : IsProbabilityMeasure J :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
        (by rw [hc.1]; infer_instance)
    exact bound P Q J K f hf hP hJ
  · intro h
    obtain ⟨B, hB⟩ := h ℝ _ distLipschitz
    let t := 2 * (max 0 (B 0) + 1)
    have ht : 0 < t := by
      dsimp [t]
      linarith [le_max_left (0 : ℝ) (B 0)]
    have hne : diagonal t ≠ (twoPoint 0 t).prod (twoPoint 0 t) := by
      intro h
      have hzero := diagonalIntegral t
      rw [h, prodIntegral t ht.le] at hzero
      linarith
    have hb := hB (twoPoint 0 t) (twoPoint 0 t) (diagonal t) (diagonalCoupling t)
      hne (prodIntegrable t) (diagonalIntegrable t)
    rw [meanGap, prodIntegral t ht.le, diagonalIntegral, sub_zero, abs_of_nonneg (by positivity),
      selfZero] at hb
    dsimp [t] at hb
    linarith [le_max_right (0 : ℝ) (B 0)]
