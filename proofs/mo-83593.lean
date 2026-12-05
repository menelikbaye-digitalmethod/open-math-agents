import OMAStatements.S_mo_83593
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

open BoundedContinuousFunction CompactlySupported CompactlySupportedContinuousMap MeasureTheory Set Topology
open OMA.S_mo_83593 (IsRadon Represents realImage)
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise

noncomputable section

private abbrev K := StoneCech ℝ
private abbrev Dual := (ℝ →ᵇ ℝ) →L[ℝ] ℝ
private abbrev CompactDual := C(K, ℝ) →L[ℝ] ℝ

private theorem extend_unit (f : ℝ →ᵇ ℝ) (x : ℝ) : OMA.S_mo_83593.extend f (stoneCechUnit x) = f x := by
  unfold OMA.S_mo_83593.extend
  dsimp only [ContinuousMap.coe_mk]
  rw [stoneCechExtend_stoneCechUnit]

private theorem eq_of_unit {g h : C(K, ℝ)}
    (heq : ∀ x : ℝ, g (stoneCechUnit x) = h (stoneCechUnit x)) : g = h :=
  DFunLike.coe_injective (stoneCech_hom_ext g.continuous h.continuous (funext heq))

private theorem unit_embedding : IsEmbedding (stoneCechUnit : ℝ → K) := by
  let a : ℝ →ᵇ ℝ := ofNormedAddCommGroup Real.arctan Real.continuous_arctan
    (Real.pi / 2) (fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(Real.arctan_mem_Ioo x).1.le, (Real.arctan_mem_Ioo x).2.le⟩)
  have ha : (OMA.S_mo_83593.extend a : K → ℝ) ∘ stoneCechUnit = Real.arctan := funext (extend_unit a)
  apply IsEmbedding.of_comp continuous_stoneCechUnit (OMA.S_mo_83593.extend a).continuous
  rw [ha]
  exact IsEmbedding.subtypeVal.comp Real.tanOrderIso.toHomeomorph.symm.isEmbedding

private theorem measurable_realImage : MeasurableSet realImage := by
  obtain ⟨S, hcompact, hS⟩ := isSigmaCompact_range (X := ℝ) continuous_stoneCechUnit
  change MeasurableSet (range (stoneCechUnit : ℝ → K))
  rw [← hS]
  exact MeasurableSet.iUnion (fun n => (hcompact n).isClosed.measurableSet)

private def restrictMap : C(K, ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (compContinuousCLM ℝ ℝ ⟨stoneCechUnit, continuous_stoneCechUnit⟩).comp
    (ContinuousMap.linearIsometryBoundedOfCompact K ℝ ℝ).toLinearIsometry.toContinuousLinearMap

private theorem restrict_extend (f : ℝ →ᵇ ℝ) : restrictMap (OMA.S_mo_83593.extend f) = f :=
  DFunLike.ext _ _ (extend_unit f)

private theorem extend_restrict (g : C(K, ℝ)) : OMA.S_mo_83593.extend (restrictMap g) = g :=
  eq_of_unit (extend_unit (restrictMap g))

private theorem norm_extend_le (f : ℝ →ᵇ ℝ) : ‖OMA.S_mo_83593.extend f‖ ≤ ‖f‖ := by
  apply ((OMA.S_mo_83593.extend f).norm_le (norm_nonneg f)).2
  let S : Set K := {y | ‖OMA.S_mo_83593.extend f y‖ ≤ ‖f‖}
  have hclosed : IsClosed S :=
    isClosed_le (OMA.S_mo_83593.extend f).continuous.norm continuous_const
  have hsubset : range (stoneCechUnit : ℝ → K) ⊆ S := by
    rintro _ ⟨x, rfl⟩
    change ‖OMA.S_mo_83593.extend f (stoneCechUnit x)‖ ≤ ‖f‖
    rw [extend_unit]
    exact f.norm_coe_le_norm x
  intro y
  exact closure_minimal hsubset hclosed (denseRange_stoneCechUnit y)

private def extendMap : (ℝ →ᵇ ℝ) →L[ℝ] C(K, ℝ) :=
  LinearMap.mkContinuous
    { toFun := OMA.S_mo_83593.extend
      map_add' f g := eq_of_unit fun x => by
        change OMA.S_mo_83593.extend (f + g) (stoneCechUnit x) =
          OMA.S_mo_83593.extend f (stoneCechUnit x) + OMA.S_mo_83593.extend g (stoneCechUnit x)
        rw [extend_unit, extend_unit, extend_unit]
        rfl
      map_smul' c f := eq_of_unit fun x => by
        change OMA.S_mo_83593.extend (c • f) (stoneCechUnit x) = c • OMA.S_mo_83593.extend f (stoneCechUnit x)
        rw [extend_unit, extend_unit]
        rfl } 1 (fun f => by
        change ‖OMA.S_mo_83593.extend f‖ ≤ 1 * ‖f‖
        rw [one_mul]
        exact norm_extend_le f)

/-- The values of the functional on the order interval from zero to a nonnegative function. -/
private def values (A : CompactDual) (f : C(K, ℝ)) : Set ℝ :=
  A '' Icc 0 f

private theorem values_nonempty (A : CompactDual) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    (values A f).Nonempty :=
  ⟨0, 0, ⟨le_rfl, hf⟩, A.map_zero⟩

private theorem values_bddAbove (A : CompactDual) (f : C(K, ℝ)) : BddAbove (values A f) := by
  refine ⟨‖A‖ * ‖f‖, ?_⟩
  rintro _ ⟨g, ⟨hg, hgf⟩, rfl⟩
  have hnorm : ‖g‖ ≤ ‖f‖ := (g.norm_le (norm_nonneg f)).2 fun x => by
    have hnonneg : 0 ≤ g x := hg x
    rw [Real.norm_of_nonneg hnonneg]
    exact (hgf x).trans (le_abs_self (f x) |>.trans (f.norm_coe_le_norm x))
  exact (le_abs_self _).trans ((A.le_opNorm g).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg A)))

private theorem values_add (A : CompactDual) {f g : C(K, ℝ)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    values A (f + g) = values A f + values A g := by
  have hinterval : Icc 0 (f + g) = Icc 0 f + Icc 0 g := by
    ext h
    constructor
    · rintro ⟨hh, hfg⟩
      let u := h ⊓ f
      have hu : u ∈ Icc 0 f := ⟨le_inf hh hf, inf_le_right⟩
      have hv : h - u ∈ Icc 0 g := by
        constructor
        · intro x
          exact sub_nonneg.mpr (min_le_left (h x) (f x))
        · intro x
          change h x - min (h x) (f x) ≤ g x
          rcases le_total (h x) (f x) with hle | hle
          · rw [min_eq_left hle, sub_self]
            exact hg x
          · rw [min_eq_right hle]
            exact sub_le_iff_le_add'.mpr (hfg x)
      exact Set.mem_add.mpr ⟨u, hu, h - u, hv, by abel⟩
    · rintro (hmem : h ∈ Icc 0 f + Icc 0 g)
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hmem
      exact ⟨fun x => add_nonneg (hu.1 x) (hv.1 x),
        fun x => add_le_add (hu.2 x) (hv.2 x)⟩
  unfold values
  rw [hinterval, Set.image_add A]

private theorem values_smul (A : CompactDual) (f : C(K, ℝ)) {r : ℝ} (hr : 0 < r) :
    values A (r • f) = OrderIso.mulLeft₀ r hr '' values A f := by
  ext y
  constructor
  · rintro ⟨g, ⟨hg, hgf⟩, rfl⟩
    have hrescale : r • (r⁻¹ • g) = g := by rw [← mul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
    refine ⟨A (r⁻¹ • g), ⟨r⁻¹ • g, ⟨fun x => mul_nonneg hinv (hg x), ?_⟩, rfl⟩, ?_⟩
    · have h : r⁻¹ • g ≤ r⁻¹ • (r • f) :=
        fun x => mul_le_mul_of_nonneg_left (hgf x) hinv
      rwa [← mul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h
    · change r * A (r⁻¹ • g) = A g
      rw [← smul_eq_mul, ← A.map_smul, hrescale]
  · rintro ⟨_, ⟨g, ⟨hg, hgf⟩, rfl⟩, rfl⟩
    exact ⟨r • g, ⟨fun x => mul_nonneg hr.le (hg x),
      fun x => mul_le_mul_of_nonneg_left (hgf x) hr.le⟩, A.map_smul r g⟩

private theorem nonneg_sup_values (A : CompactDual) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    0 ≤ sSup (values A f) :=
  le_csSup (values_bddAbove A f) ⟨0, ⟨le_rfl, hf⟩, A.map_zero⟩

private def positiveNN (A : CompactDual) : C_c(K, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := (sSup (values A f.toReal.toContinuousMap)).toNNReal
  map_add' f g := by
    have hf : 0 ≤ f.toReal.toContinuousMap := toReal_nonneg
    have hg : 0 ≤ g.toReal.toContinuousMap := toReal_nonneg
    change (sSup (values A (f + g).toReal.toContinuousMap)).toNNReal =
      (sSup (values A f.toReal.toContinuousMap)).toNNReal +
        (sSup (values A g.toReal.toContinuousMap)).toNNReal
    rw [toReal_add]
    change (sSup (values A (f.toReal.toContinuousMap + g.toReal.toContinuousMap))).toNNReal = _
    rw [values_add A hf hg,
      csSup_add (values_nonempty A hf) (values_bddAbove A _)
        (values_nonempty A hg) (values_bddAbove A _),
      Real.toNNReal_add (nonneg_sup_values A hf) (nonneg_sup_values A hg)]
  map_smul' r f := by
    have hf : 0 ≤ f.toReal.toContinuousMap := toReal_nonneg
    change (sSup (values A (r • f).toReal.toContinuousMap)).toNNReal =
      r * (sSup (values A f.toReal.toContinuousMap)).toNNReal
    rw [toReal_smul]
    change (sSup (values A ((r : ℝ) • f.toReal.toContinuousMap))).toNNReal = _
    rcases eq_or_lt_of_le r.coe_nonneg with hr | hr
    · have hz : r = 0 := by exact_mod_cast hr.symm
      subst r
      have hv : values A 0 = {0} := by simp [values, Icc_self]
      simp [hv]
    · rw [values_smul A _ hr, ← (OrderIso.mulLeft₀ (r : ℝ) hr).map_csSup'
        (values_nonempty A hf) (values_bddAbove A _)]
      change ((r : ℝ) * sSup (values A f.toReal.toContinuousMap)).toNNReal = _
      rw [Real.toNNReal_mul r.coe_nonneg, Real.toNNReal_coe]

private def positive (A : CompactDual) : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
  toRealPositiveLinear (positiveNN A)

private def linearOnCompactSupport (A : CompactDual) : C_c(K, ℝ) →ₗ[ℝ] ℝ where
  toFun f := A f.toContinuousMap
  map_add' f g := A.map_add f.toContinuousMap g.toContinuousMap
  map_smul' r f := A.map_smul r f.toContinuousMap

private theorem le_positive (A : CompactDual) {f : C_c(K, ℝ)} (hf : 0 ≤ f) :
    linearOnCompactSupport A f ≤ positive A f := by
  have hpart : f.nnrealPart.toReal = f := by
    ext x
    rw [toReal_apply, nnrealPart_apply]
    exact Real.coe_toNNReal _ (hf x)
  rw [positive, ← hpart, eq_toRealPositiveLinear_toReal, hpart]
  change A f.toContinuousMap ≤ ↑(sSup (values A f.nnrealPart.toReal.toContinuousMap)).toNNReal
  rw [hpart, Real.coe_toNNReal _ (nonneg_sup_values A hf)]
  exact le_csSup (values_bddAbove A f.toContinuousMap)
    ⟨f.toContinuousMap, ⟨hf, le_rfl⟩, rfl⟩

private def negative (A : CompactDual) : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ ((positive A).toLinearMap - linearOnCompactSupport A)
    fun _ hf => sub_nonneg.mpr (le_positive A hf)

private theorem integrable_compact (μ : Measure K) [IsFiniteMeasure μ] (g : C(K, ℝ)) :
    Integrable g μ :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_signed (μ : SignedMeasure K) (g : C(K, ℝ)) :
    μ.Integrable g := by
  change Integrable g μ.variation
  rw [← μ.totalVariation_eq_variation]
  exact integrable_compact μ.totalVariation g

private theorem signed_integral_sub (a b : Measure K) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (g : C(K, ℝ)) :
    (∫ᵛ y, g y ∂<•(a.toSignedMeasure - b.toSignedMeasure)) =
      (∫ y, g y ∂a) - (∫ y, g y ∂b) := by
  rw [VectorMeasure.integral_sub_vectorMeasure
    (integrable_signed a.toSignedMeasure g) (integrable_signed b.toSignedMeasure g)]
  simp only [VectorMeasure.integral_toSignedMeasure]

private theorem represents_of_integral (L : Dual) (μ : SignedMeasure K)
    (h : ∀ f : ℝ →ᵇ ℝ, L f = (∫ᵛ y, OMA.S_mo_83593.extend f y ∂<•μ)) : Represents L μ := by
  intro f
  exact ⟨h f, (h f).trans
    (VectorMeasure.setIntegral_add_compl measurable_realImage (integrable_signed μ (OMA.S_mo_83593.extend f))).symm⟩

private theorem exists_representation (L : Dual) : ∃ μ : SignedMeasure K,
    IsRadon μ ∧ Represents L μ := by
  let A : CompactDual := L.comp restrictMap
  let a := RealRMK.rieszMeasure (positive A)
  let b := RealRMK.rieszMeasure (negative A)
  refine ⟨a.toSignedMeasure - b.toSignedMeasure, ⟨a, b, inferInstance, inferInstance,
    inferInstance, inferInstance, rfl⟩, represents_of_integral L _ (fun f => ?_)⟩
  let g : C_c(K, ℝ) := ⟨OMA.S_mo_83593.extend f, HasCompactSupport.of_compactSpace _⟩
  rw [signed_integral_sub]
  change L f = (∫ y, g y ∂a) - (∫ y, g y ∂b)
  rw [RealRMK.integral_rieszMeasure (positive A) g, RealRMK.integral_rieszMeasure (negative A) g]
  change L f = positive A g - (positive A g - L (restrictMap (OMA.S_mo_83593.extend f)))
  rw [restrict_extend, sub_sub_cancel]

private theorem unique_representation {L : Dual} {μ ν : SignedMeasure K}
    (hμ : IsRadon μ ∧ Represents L μ) (hν : IsRadon ν ∧ Represents L ν) : μ = ν := by
  obtain ⟨⟨a, b, ha, hb, haReg, hbReg, rfl⟩, hμ⟩ := hμ
  obtain ⟨⟨c, d, hc, hd, hcReg, hdReg, rfl⟩, hν⟩ := hν
  have : (a + d).InnerRegular := inferInstance
  have : (c + b).InnerRegular := inferInstance
  have : (a + d).Regular := inferInstance
  have : (c + b).Regular := inferInstance
  have hsum : a + d = c + b := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    have h := ((hμ (restrictMap g.toContinuousMap)).1).symm.trans
      (hν (restrictMap g.toContinuousMap)).1
    rw [extend_restrict, signed_integral_sub, signed_integral_sub] at h
    rw [integral_add_measure g.integrable g.integrable,
      integral_add_measure g.integrable g.integrable]
    change (∫ y, g y ∂a) - (∫ y, g y ∂b) =
      (∫ y, g y ∂c) - (∫ y, g y ∂d) at h
    exact sub_eq_sub_iff_add_eq_add.mp h
  have hsigned := Measure.toSignedMeasure_congr hsum
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hsigned
  exact sub_eq_sub_iff_add_eq_add.mpr hsigned

private def integrateCompact (μ : SignedMeasure K) : CompactDual := by
  letI : IsFiniteMeasure μ.variation :=
    μ.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure μ.totalVariation)
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  refine LinearMap.mkContinuous
    { toFun g := ∫ᵛ y, g y ∂[B; μ]
      map_add' g h := VectorMeasure.integral_add (integrable_signed μ g) (integrable_signed μ h)
      map_smul' r g := VectorMeasure.integral_smul (g : K → ℝ) μ B r }
    (‖B‖ * μ.variation.real univ) (fun g => ?_)
  change ‖∫ᵛ y, g y ∂[B; μ]‖ ≤ _
  rw [mul_comm, ← mul_assoc]
  exact VectorMeasure.norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall (g.norm_coe_le_norm))

theorem OMA.solution : type_of% @OMA.S_mo_83593.main := by
  refine ⟨unit_embedding, measurable_realImage, fun f => ⟨extend_unit f, fun _ h =>
    eq_of_unit (fun x => (h x).trans (extend_unit f x).symm)⟩, ?_, ?_⟩
  · intro L
    obtain ⟨μ, hμ⟩ := exists_representation L
    exact ⟨μ, hμ, fun _ hν => unique_representation hν hμ⟩
  · intro μ _
    let L := (integrateCompact μ).comp extendMap
    refine ⟨L, represents_of_integral L μ (fun _ => rfl), ?_⟩
    intro L' hL'
    exact DFunLike.ext _ _ (fun f => (hL' f).1)

end
