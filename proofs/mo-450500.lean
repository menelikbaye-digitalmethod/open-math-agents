import OMAStatements.S_mo_450500

-- Crux: for every nondiscrete locally compact Hausdorff topological field k
-- with its Borel measurable space, every regular additive Haar measure μ on k,
-- and every measurable F : k → ℝ≥0∞, we have
-- ∫⁻ x, (D x)⁻² * F (x⁻¹) ∂μ = ∫⁻ x, F x ∂μ,
-- where D 0 = 0 and D x = fieldAbs μ (Units.mk0 x hx) for every x ≠ 0.

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ENNReal NNReal Matrix Pointwise

namespace OMA.S_mo_450500

variable {k : Type*} [Field k] [TopologicalSpace k] [IsTopologicalDivisionRing k]
  [MeasurableSpace k] [BorelSpace k] [T2Space k] [LocallyCompactSpace k]
variable (μ : Measure k) [μ.IsAddHaarMeasure] [μ.Regular]

private theorem map_dilation (a : kˣ) :
    μ.map (fun x => (a : k)⁻¹ * x) = fieldAbs μ a • μ := by
  rw [← Units.val_inv_eq_inv_val]
  let e := ContinuousAddEquiv.mulLeft a⁻¹
  have : (μ.map e).Regular := Measure.Regular.map e.toHomeomorph
  exact Measure.isAddLeftInvariant_eq_smul_of_regular (μ.map e) μ

private theorem abs_eq_char (a : kˣ) :
    fieldAbs μ a = distribHaarChar k a :=
  addHaarScalarFactor_smul_eq_distribHaarChar μ a

private theorem abs_pos (a : kˣ) : 0 < fieldAbs μ a := by
  rw [abs_eq_char]
  exact distribHaarChar_pos

private theorem abs_one : fieldAbs μ (1 : kˣ) = 1 := by
  simp [abs_eq_char]

private theorem abs_mul (a b : kˣ) : fieldAbs μ (a * b) = fieldAbs μ a * fieldAbs μ b := by
  simp [abs_eq_char]

private theorem abs_inv (a : kˣ) : fieldAbs μ a⁻¹ = (fieldAbs μ a)⁻¹ := by
  simp [abs_eq_char]

private theorem measure_dilation (a : kˣ) (s : Set k) :
    μ ((fun x => (a : k) * x) '' s) = (fieldAbs μ a : ℝ≥0∞) * μ s := by
  rw [abs_eq_char, distribHaarChar_mul]
  rfl

private theorem zero_not_isolated (hnd : ¬ DiscreteTopology k) :
    (𝓝[≠] (0 : k)).NeBot := by
  by_contra h
  have hp : (𝓝[≠] (0 : k)) = ⊥ := not_neBot.mp h
  apply hnd
  exact discreteTopology_iff_isOpen_singleton_zero.mpr
    ((isOpen_singleton_iff_punctured_nhds 0).mpr hp)

private theorem compact_mul_tube {C U : Set k} (hC : IsCompact C) (hU : IsOpen U)
    {a : k} (ha : ∀ x ∈ C, a * x ∈ U) :
    ∀ᶠ b in 𝓝 a, ∀ x ∈ C, b * x ∈ U := by
  let F : k × k → k := fun p => p.1 * p.2
  have hF : Continuous F := by fun_prop
  have hp : ({a} : Set k) ×ˢ C ⊆ F ⁻¹' U := by
    rintro ⟨b, x⟩ ⟨hb, hx⟩
    have hb : b = a := mem_singleton_iff.mp hb
    subst b
    exact ha x hx
  obtain ⟨V, W, hVo, _, haV, hCW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hC (hU.preimage hF) hp
  filter_upwards [hVo.mem_nhds (haV (mem_singleton a))] with b hb x hx
  exact hVW (show (b, x) ∈ V ×ˢ W from ⟨hb, hCW hx⟩)

private theorem compact_basis (μ : Measure k) [μ.IsAddHaarMeasure] [μ.Regular]
    (hnd : ¬ DiscreteTopology k) :
    ∃ (C : Set k) (a : kˣ), IsCompact C ∧ C ∈ 𝓝 (0 : k) ∧
      Antitone (fun n : ℕ => (fun x => (a : k) ^ n * x) '' C) ∧
      (𝓝 (0 : k)).HasBasis (fun _ : ℕ => True)
        (fun n => (fun x => (a : k) ^ n * x) '' C) := by
  haveI := zero_not_isolated hnd
  haveI : NullSingletonClass μ := Measure.IsAddHaarMeasure.nullSingletonClass μ
  obtain ⟨C, hC, hC₀⟩ := exists_compact_mem_nhds (0 : k)
  have hCpos := measure_pos_of_mem_nhds μ hC₀
  obtain ⟨U, h0U, hU, hμU⟩ := ({0} : Set k).exists_isOpen_lt_of_lt
    (μ := μ) (μ C) (by simpa using hCpos)
  have hv := compact_mul_tube hC (hU.inter isOpen_interior) (a := 0)
    (fun x _ => by simpa using ⟨h0U (mem_singleton 0), mem_interior_iff_mem_nhds.mpr hC₀⟩)
  have hv' := hv.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0 : k) ≤ 𝓝 0)
  have hneq : ∀ᶠ x in 𝓝[≠] (0 : k), x ∈ ({0}ᶜ : Set k) := self_mem_nhdsWithin
  obtain ⟨a, ha₀, ha⟩ := (hneq.and hv').exists
  have ha₀ : a ≠ 0 := fun e => ha₀ (by simp [e])
  let u := Units.mk0 a ha₀
  have hsmall : fieldAbs μ u < 1 := by
    have hlt : (fieldAbs μ u : ℝ≥0∞) * μ C < 1 * μ C := by
      rw [← measure_dilation, one_mul]
      exact (measure_mono (image_subset_iff.mpr fun x hx => (ha x hx).1)).trans_lt hμU
    have hh : (fieldAbs μ u : ℝ≥0∞) < 1 := by
      by_contra! H
      exact (not_lt_of_ge (mul_le_mul_left H (μ C))) hlt
    exact_mod_cast hh
  let E : ℕ → Set k := fun n => (fun x => a ^ n * x) '' C
  have hEc (n : ℕ) : IsCompact (E n) := hC.image (continuous_const_mul _)
  have hEn (n : ℕ) : E n ∈ 𝓝 (0 : k) := by
    let e := Homeomorph.mulLeft₀ (a ^ n) (pow_ne_zero _ ha₀)
    have he := e.isOpenMap.image_mem_nhds hC₀
    simpa [e, E] using he
  have hEa : Antitone E := antitone_nat_of_succ_le fun n => by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨a * x, interior_subset (ha x hx).2, ?_⟩
    change a ^ n * (a * x) = a ^ (n + 1) * x
    rw [pow_succ, mul_assoc]
  have hEm (n : ℕ) : μ (E n) = (fieldAbs μ u : ℝ≥0∞) ^ n * μ C := by
    change μ ((fun x => ((u ^ n : kˣ) : k) * x) '' C) = _
    rw [measure_dilation]
    simp [abs_eq_char]
  have hzero : ⋂ n, E n ⊆ ({0} : Set k) := by
    intro x hx
    by_contra h
    have hx₀ : x ≠ 0 := fun hx₀ => h (by simp [hx₀])
    let V : Set k := {v | ∀ y ∈ C, v * y ∈ interior C}
    have hV : V ∈ 𝓝 (0 : k) := compact_mul_tube hC isOpen_interior
      (fun y _ => by simpa using mem_interior_iff_mem_nhds.mpr hC₀)
    have hVpos : 0 < μ ((fun v => x * v) '' V) := by
      change 0 < μ ((fun v => ((Units.mk0 x hx₀ : kˣ) : k) * v) '' V)
      rw [measure_dilation]
      exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr (abs_pos μ (Units.mk0 x hx₀)).ne')
        (measure_pos_of_mem_nhds μ hV).ne'
    have hle (n : ℕ) : μ ((fun v => x * v) '' V) ≤ μ (E n) := by
      apply measure_mono
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨y, hy, rfl⟩ := mem_iInter.mp hx n
      exact ⟨v * y, interior_subset (hv y hy), by ring⟩
    have ht : Tendsto (fun n => μ (E n)) atTop (𝓝 0) := by
      simp_rw [hEm]
      have hs : (fieldAbs μ u : ℝ≥0∞) < 1 := by exact_mod_cast hsmall
      simpa using ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hs) (Or.inr hC.measure_lt_top.ne)
    exact hVpos.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle)
  refine ⟨C, u, hC, hC₀, hEa, ⟨fun s => ?_⟩⟩
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' hEa.directed_ge hEc
      (fun n => (hEc n).isClosed)
      (fun x hx => by simpa [mem_singleton_iff.mp (hzero hx)] using hs)
    exact ⟨n, trivial, hn⟩
  · rintro ⟨n, _, hn⟩
    exact mem_of_superset (hEn n) hn

private theorem nonzero_mem_nhds_zero (hnd : ¬ DiscreteTopology k) {C : Set k}
    (hC : C ∈ 𝓝 (0 : k)) : ∃ y ∈ C, y ≠ 0 := by
  have := zero_not_isolated hnd
  have hneq : ∀ᶠ x in 𝓝[≠] (0 : k), x ∈ ({0}ᶜ : Set k) := self_mem_nhdsWithin
  obtain ⟨y, hy₀, hyC⟩ := (hneq.and
    (show ∀ᶠ y in 𝓝[≠] (0 : k), y ∈ C from mem_nhdsWithin_of_mem_nhds hC)).exists
  exact ⟨y, hyC, fun e => hy₀ (by simp [e])⟩

private theorem exists_pow_mul_mem {C : Set k} {a : kˣ}
    (hb : (𝓝 (0 : k)).HasBasis (fun _ : ℕ => True)
      (fun n => (fun x => (a : k) ^ n * x) '' C))
    (hC₀ : C ∈ 𝓝 (0 : k)) {y : k} (hyC : y ∈ C) (hy : y ≠ 0) (x : k) :
    ∃ n : ℕ, (a : k) ^ n * x ∈ C := by
  have hx' : (fun t : k => t * (y⁻¹ * x)) ⁻¹' C ∈ 𝓝 0 :=
    (continuous_mul_const (y⁻¹ * x)).continuousAt (by simpa using hC₀)
  obtain ⟨m, _, hm⟩ := hb.mem_iff.mp hx'
  refine ⟨m, ?_⟩
  have hh := hm (mem_image_of_mem (fun z => (a : k) ^ m * z) hyC)
  change (a : k) ^ m * y * (y⁻¹ * x) ∈ C at hh
  rwa [mul_assoc, ← mul_assoc y, mul_inv_cancel₀ hy, one_mul] at hh

private theorem second_countable_field (μ : Measure k) [μ.IsAddHaarMeasure] [μ.Regular]
    (hnd : ¬ DiscreteTopology k) : SecondCountableTopology k := by
  obtain ⟨C, a, hC, hC₀, _, hb⟩ := compact_basis μ hnd
  obtain ⟨y, hyC, hy⟩ := nonzero_mem_nhds_zero hnd hC₀
  let S : ℕ → Set k := fun n => (fun x => (a : k)⁻¹ ^ n * x) '' C
  have hcover : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨m, hz⟩ := exists_pow_mul_mem hb hC₀ hyC hy x
    exact mem_iUnion.mpr ⟨m, (a : k) ^ m * x, hz, by
      change (a : k)⁻¹ ^ m * ((a : k) ^ m * x) = x
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ a.ne_zero, one_pow, one_mul]⟩
  haveI : SigmaCompactSpace k := ⟨hcover ▸
    isSigmaCompact_iUnion_of_isCompact S (fun n => hC.image (continuous_const_mul _))⟩
  haveI : (𝓝 (0 : k)).IsCountablyGenerated := hb.isCountablyGenerated
  letI : UniformSpace k := IsTopologicalAddGroup.rightUniformSpace k
  haveI : (uniformity k).IsCountablyGenerated := by
    change (Filter.comap (fun p : k × k => p.2 + -p.1) (𝓝 (0 : k))).IsCountablyGenerated
    infer_instance
  letI : PseudoMetricSpace k := TopologicalSpace.pseudoMetrizableSpacePseudoMetric k
  infer_instance

private theorem compact_reciprocals (μ : Measure k) [μ.IsAddHaarMeasure] [μ.Regular]
    (hnd : ¬ DiscreteTopology k) :
    ∃ C D : Set k, IsCompact C ∧ IsCompact D ∧ ∀ x ∉ C, x⁻¹ ∈ D := by
  classical
  obtain ⟨C, a, hC, hC₀, hanti, hb⟩ := compact_basis μ hnd
  obtain ⟨y, hyC, hy⟩ := nonzero_mem_nhds_zero hnd hC₀
  let A := (fun x : k => (a : k) * x) '' C
  have hA₀ : A ∈ 𝓝 (0 : k) := by
    apply hb.mem_iff.mpr
    exact ⟨1, trivial, by simp [A]⟩
  have h0A : (0 : k) ∈ interior A := mem_interior_iff_mem_nhds.mpr hA₀
  let Q := (fun x : k => y⁻¹ * x) '' C
  let R := (fun x : k => x⁻¹) '' (C \ interior A)
  have hQ : IsCompact Q := hC.image (continuous_const_mul _)
  have hR : IsCompact R := (hC.diff isOpen_interior).image_of_continuousOn
    (continuousOn_inv₀.mono (fun x hx e => hx.2 (e ▸ h0A)))
  let P : k × k → k := fun p => p.1 * p.2
  refine ⟨C, P '' (Q ×ˢ R), hC, (hQ.prod hR).image (by fun_prop), ?_⟩
  intro x hx
  have hex := exists_pow_mul_mem hb hC₀ hyC hy x
  let n := Nat.find hex
  have hn : (a : k) ^ n * x ∈ C := Nat.find_spec hex
  have hn₀ : n ≠ 0 := by
    intro e
    apply hx
    simpa [e] using hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  have hnot : (a : k) ^ n * x ∉ interior A := by
    intro hi
    obtain ⟨z, hz, he⟩ := interior_subset hi
    change (a : k) * z = (a : k) ^ n * x at he
    rw [hm, pow_succ', mul_assoc] at he
    have hze := mul_left_cancel₀ a.ne_zero he
    exact Nat.find_min hex (show m < n by omega) (hze ▸ hz)
  have hp : (a : k) ^ n ∈ Q := by
    have hny : (a : k) ^ n * y ∈ C := by
      have hs := hanti (Nat.zero_le n) (mem_image_of_mem (fun z => (a : k) ^ n * z) hyC)
      simpa using hs
    exact ⟨(a : k) ^ n * y, hny, by
      change y⁻¹ * ((a : k) ^ n * y) = (a : k) ^ n
      rw [mul_comm ((a : k) ^ n), ← mul_assoc, inv_mul_cancel₀ hy, one_mul]⟩
  refine ⟨((a : k) ^ n, ((a : k) ^ n * x)⁻¹), ⟨hp, ⟨_, ⟨hn, hnot⟩, rfl⟩⟩, ?_⟩
  change (a : k) ^ n * ((a : k) ^ n * x)⁻¹ = x⁻¹
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ a.ne_zero), one_mul]

private theorem lintegral_dilation (a : kˣ) (F : k → ℝ≥0∞) :
    (∫⁻ x, F ((a : k) * x) ∂μ) =
      (fieldAbs μ a : ℝ≥0∞)⁻¹ * ∫⁻ x, F x ∂μ := by
  have h := map_dilation μ a⁻¹
  simp only [Units.val_inv_eq_inv_val, inv_inv, abs_inv] at h
  rw [← (measurableEmbedding_mulLeft₀ a.ne_zero).lintegral_map, h, lintegral_smul_measure]
  change (((fieldAbs μ a)⁻¹ : ℝ≥0) : ℝ≥0∞) * _ = _
  rw [ENNReal.coe_inv (abs_pos μ a).ne']

private noncomputable def absZero (μ : Measure k) [μ.IsAddHaarMeasure] (x : k) : ℝ≥0∞ := by
  classical
  exact if hx : x = 0 then 0 else (fieldAbs μ (Units.mk0 x hx) : ℝ≥0∞)

private theorem absZero_unit (a : kˣ) : absZero μ (a : k) = fieldAbs μ a := by
  simp only [absZero, dif_neg a.ne_zero, Units.mk0_val]

private theorem absZero_mul (x y : k) :
    absZero μ (x * y) = absZero μ x * absZero μ y := by
  by_cases hx : x = 0
  · simp [hx, absZero]
  by_cases hy : y = 0
  · simp [hy, absZero]
  let a := Units.mk0 x hx
  let b := Units.mk0 y hy
  change absZero μ (↑(a * b) : k) = absZero μ (a : k) * absZero μ (b : k)
  simp only [absZero_unit, abs_mul, ENNReal.coe_mul]

private theorem absZero_inv (x : k) (hx : x ≠ 0) :
    absZero μ x⁻¹ = (absZero μ x)⁻¹ := by
  let a := Units.mk0 x hx
  change absZero μ (↑a⁻¹ : k) = (absZero μ (a : k))⁻¹
  rw [absZero_unit, absZero_unit, abs_inv, ENNReal.coe_inv (abs_pos μ a).ne']

private theorem absZero_ne_zero {x : k} (hx : x ≠ 0) : absZero μ x ≠ 0 := by
  rw [absZero, dif_neg hx]
  exact ENNReal.coe_ne_zero.mpr (abs_pos μ (Units.mk0 x hx)).ne'

private theorem absZero_ne_top (x : k) : absZero μ x ≠ ∞ := by
  by_cases hx : x = 0 <;> simp [absZero, hx]

private theorem measurable_absZero [SecondCountableTopology k] : Measurable (absZero μ) := by
  obtain ⟨C, hC, hC₀⟩ := exists_compact_mem_nhds (0 : k)
  have hCpos := measure_pos_of_mem_nhds μ hC₀
  let c : k → ℝ≥0∞ := C.indicator fun _ => 1
  have hc : Measurable c := measurable_const.indicator hC.isClosed.measurableSet
  have hci : ∫⁻ x, c x ∂μ = μ C := lintegral_indicator_one hC.isClosed.measurableSet
  let L : k → ℝ≥0∞ := fun x => ∫⁻ y, c (x⁻¹ * y) ∂μ
  have hL : Measurable L := Measurable.lintegral_prod_right (by
    change Measurable (fun p : k × k => c (p.1⁻¹ * p.2))
    fun_prop)
  have he : absZero μ = ({0}ᶜ : Set k).indicator (fun x => L x / μ C) := by
    funext x
    by_cases hx : x = 0
    · simp [hx, absZero]
    rw [indicator_of_mem (by simpa using hx)]
    let a := Units.mk0 x hx
    change absZero μ (a : k) = (∫⁻ y, c ((a : k)⁻¹ * y) ∂μ) / μ C
    rw [absZero_unit, ← Units.val_inv_eq_inv_val, lintegral_dilation, hci, abs_inv,
      ENNReal.coe_inv (abs_pos μ a).ne', inv_inv,
      ENNReal.mul_div_cancel_right hCpos.ne' hC.measure_lt_top.ne]
  rw [he]
  exact (hL.div_const _).indicator isClosed_singleton.isOpen_compl.measurableSet

private theorem lintegral_dilation₀ {a : k} (ha : a ≠ 0) (F : k → ℝ≥0∞) :
    (∫⁻ x, F (a * x) ∂μ) = (absZero μ a)⁻¹ * ∫⁻ x, F x ∂μ := by
  change _ = (absZero μ (↑(Units.mk0 a ha) : k))⁻¹ * _
  rw [absZero_unit]
  exact lintegral_dilation μ (Units.mk0 a ha) F

private theorem lintegral_inversion [SecondCountableTopology k] [NullSingletonClass μ]
    (F : k → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, ((absZero μ x)⁻¹)^2 * F x⁻¹ ∂μ) = ∫⁻ x, F x ∂μ := by
  obtain ⟨C, hC, hC₀⟩ := exists_compact_mem_nhds (0 : k)
  let c : k → ℝ≥0∞ := C.indicator fun _ => 1
  have hc : Measurable c := measurable_const.indicator hC.isClosed.measurableSet
  have hci : ∫⁻ x, c x ∂μ = μ C := lintegral_indicator_one hC.isClosed.measurableSet
  have hD := measurable_absZero μ
  have hae : ∀ᵐ x : k ∂μ, x ≠ 0 := μ.ae_ne 0
  let H : k → k → ℝ≥0∞ := fun a b => c a * (absZero μ a)⁻¹ * F (b / a)
  have hH : Measurable (Function.uncurry H) := by
    change Measurable (fun p : k × k => c p.1 * (absZero μ p.1)⁻¹ * F (p.2 / p.1))
    fun_prop
  have hfirst : (∫⁻ a, ∫⁻ b, H a b ∂μ ∂μ) = μ C * ∫⁻ x, F x ∂μ := by
    rw [← hci, ← lintegral_mul_const _ hc]
    apply lintegral_congr_ae
    filter_upwards [hae] with a ha
    change (∫⁻ b, c a * (absZero μ a)⁻¹ * F (b / a) ∂μ) = _
    have hm : Measurable (fun b : k => F (b / a)) := by fun_prop
    rw [lintegral_const_mul _ hm]
    simp_rw [div_eq_mul_inv, mul_comm _ a⁻¹]
    rw [lintegral_dilation₀ μ (inv_ne_zero ha) F, absZero_inv μ a ha, inv_inv,
      mul_assoc, ENNReal.inv_mul_cancel_left (absZero_ne_zero μ ha) (absZero_ne_top μ a)]
  have hslice (b : k) (hb : b ≠ 0) :
      (∫⁻ a, H a b ∂μ) = ∫⁻ v, c (b * v) * ((absZero μ v)⁻¹ * F v⁻¹) ∂μ := by
    calc
      _ = absZero μ b * ∫⁻ v, H (b * v) b ∂μ := by
        rw [lintegral_dilation₀ μ hb (fun a => H a b), ENNReal.mul_inv_cancel_left
          (absZero_ne_zero μ hb) (absZero_ne_top μ b)]
      _ = _ := by
        have hm : Measurable (fun v => H (b * v) b) := hH.comp (by fun_prop :
          Measurable (fun v : k => (b * v, b)))
        rw [← lintegral_const_mul _ hm]
        apply lintegral_congr_ae
        filter_upwards [hae] with v hv
        have he : b / (b * v) = v⁻¹ := by field_simp
        change absZero μ b * (c (b * v) * (absZero μ (b * v))⁻¹ * F (b / (b * v))) = _
        rw [he, absZero_mul, ENNReal.mul_inv (Or.inl (absZero_ne_zero μ hb))
          (Or.inl (absZero_ne_top μ b))]
        calc
          _ = (absZero μ b * (absZero μ b)⁻¹) *
              (c (b * v) * ((absZero μ v)⁻¹ * F v⁻¹)) := by ac_rfl
          _ = _ := by rw [ENNReal.mul_inv_cancel (absZero_ne_zero μ hb)
            (absZero_ne_top μ b), one_mul]
  let J : k → k → ℝ≥0∞ := fun b v => c (b * v) * ((absZero μ v)⁻¹ * F v⁻¹)
  have hJ : Measurable (Function.uncurry J) := by
    change Measurable (fun p : k × k => c (p.1 * p.2) * ((absZero μ p.2)⁻¹ * F p.2⁻¹))
    fun_prop
  have hsecond : (∫⁻ b, ∫⁻ a, H a b ∂μ ∂μ) =
      μ C * ∫⁻ v, ((absZero μ v)⁻¹)^2 * F v⁻¹ ∂μ := by
    calc
      _ = ∫⁻ b, ∫⁻ v, J b v ∂μ ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hae] with b hb using hslice b hb
      _ = ∫⁻ v, ∫⁻ b, J b v ∂μ ∂μ := lintegral_lintegral_swap hJ.aemeasurable
      _ = _ := by
        rw [← lintegral_const_mul _ (by fun_prop : Measurable
          (fun v => ((absZero μ v)⁻¹)^2 * F v⁻¹))]
        apply lintegral_congr_ae
        filter_upwards [hae] with v hv
        change (∫⁻ b, c (b * v) * ((absZero μ v)⁻¹ * F v⁻¹) ∂μ) = _
        have hm : Measurable (fun b : k => c (b * v)) := by fun_prop
        rw [lintegral_mul_const _ hm]
        simp_rw [mul_comm _ v]
        rw [lintegral_dilation₀ μ hv c, hci, pow_two]
        ac_rfl
  have h := hfirst.symm.trans ((lintegral_lintegral_swap hH.aemeasurable).trans hsecond)
  exact ((ENNReal.mul_right_inj (measure_pos_of_mem_nhds μ hC₀).ne'
    hC.measure_lt_top.ne).mp h).symm

private noncomputable def invWeight (μ : Measure k) [μ.IsAddHaarMeasure] (x : k) : ℝ≥0 :=
  (((absZero μ x)⁻¹)^2).toNNReal

private theorem measurable_invWeight [SecondCountableTopology k] :
    Measurable (invWeight μ) := by
  have h := measurable_absZero μ
  unfold invWeight
  fun_prop

private theorem map_inversion [SecondCountableTopology k] [NullSingletonClass μ] :
    (μ.withDensity (fun x => (invWeight μ x : ℝ≥0∞))).map (fun x => x⁻¹) = μ := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hI : Measurable (fun x : k => x⁻¹) := by fun_prop
  have hW : Measurable (fun x => (invWeight μ x : ℝ≥0∞)) :=
    (measurable_invWeight μ).coe_nnreal_ennreal
  rw [lintegral_map hF hI]
  have hFI : Measurable (fun x : k => F x⁻¹) := hF.comp hI
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hFI]
  refine (lintegral_congr_ae ?_).trans (lintegral_inversion μ F hF)
  filter_upwards [μ.ae_ne (0 : k)] with x hx
  have h₀ := absZero_ne_zero μ hx
  have ht : ((absZero μ x)⁻¹)^2 ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr h₀)
  change (↑((((absZero μ x)⁻¹)^2).toNNReal) : ℝ≥0∞) * F x⁻¹ = _
  rw [ENNReal.coe_toNNReal ht]

private theorem integral_inversion [SecondCountableTopology k] [NullSingletonClass μ]
    (F : k → ℂ) (hF : Measurable F) :
    (∫ x, invWeight μ x • F x⁻¹ ∂μ) = ∫ x, F x ∂μ := by
  let ν := μ.withDensity (fun x => (invWeight μ x : ℝ≥0∞))
  have hI : Measurable (fun x : k => x⁻¹) := by fun_prop
  calc
    _ = ∫ x, F x⁻¹ ∂ν :=
      (integral_withDensity_eq_integral_smul (measurable_invWeight μ) _).symm
    _ = ∫ x, F x ∂ν.map (fun x => x⁻¹) :=
      (integral_map hI.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by rw [show ν.map (fun x => x⁻¹) = μ from map_inversion μ]

private theorem integrable_inversion [SecondCountableTopology k] [NullSingletonClass μ]
    (F : k → ℂ) (hF : Measurable F) (hi : Integrable F μ) :
    Integrable (fun x => invWeight μ x • F x⁻¹) μ := by
  let ν := μ.withDensity (fun x => (invWeight μ x : ℝ≥0∞))
  have hI : Measurable (fun x : k => x⁻¹) := by fun_prop
  have hν : ν.map (fun x => x⁻¹) = μ := map_inversion μ
  rw [← hν] at hi
  exact (integrable_withDensity_iff_integrable_smul (measurable_invWeight μ)).mp
    ((integrable_map_measure hF.aestronglyMeasurable hI.aemeasurable).mp hi)

private abbrev unipotent (x : k) : GL2 k := upperTriangular 1 1 x

private theorem unipotent_zero : unipotent (0 : k) = 1 := by
  apply Units.ext
  exact Matrix.one_fin_two.symm

private theorem continuous_unipotent : Continuous (unipotent : k → GL2 k) := by
  suffices unipotent = (Matrix.GeneralLinearGroup.upperRightHom (R := k) : k → GL2 k) by
    rw [this]
    exact Matrix.GeneralLinearGroup.continuous_upperRightHom
  funext x
  apply Units.ext
  rfl

private theorem chart_triangular (a b : kˣ) (t x : k) :
    w * unipotent x * upperTriangular a b t =
      upperTriangular b a 0 * (w * unipotent ((t + x * (b : k)) / (a : k))) := by
  apply Units.ext
  change !![(0 : k), 1; -1, 0] * !![1, x; 0, 1] * !![(a : k), t; 0, (b : k)] =
    !![(b : k), 0; 0, (a : k)] * (!![0, 1; -1, 0] *
      !![1, (t + x * (b : k)) / (a : k); 0, 1])
  simp only [Matrix.mul_fin_two, zero_mul, mul_zero, zero_add, add_zero, one_mul,
    mul_one, neg_mul, mul_neg]
  have h : (a : k) * ((t + x * (b : k)) / (a : k)) = t + x * (b : k) := by
    field_simp
  simp [h, add_comm]

private theorem chart_weyl (x : k) (hx : x ≠ 0) :
    w * unipotent x * w =
      upperTriangular (-(Units.mk0 x hx)⁻¹) (-Units.mk0 x hx) 1 *
        (w * unipotent (-x⁻¹)) := by
  apply Units.ext
  change !![(0 : k), 1; -1, 0] * !![1, x; 0, 1] * !![0, 1; -1, 0] =
    !![-x⁻¹, 1; 0, -x] * (!![0, 1; -1, 0] * !![1, -x⁻¹; 0, 1])
  simp [Matrix.mul_fin_two, hx]

private theorem abs_neg (u : kˣ) : fieldAbs μ (-u) = fieldAbs μ u := by
  have h : fieldAbs μ (-(1 : kˣ)) * fieldAbs μ (-(1 : kˣ)) = 1 := by
    rw [← abs_mul]
    simp [abs_one]
  have hh : fieldAbs μ (-(1 : kˣ)) = 1 := by
    nlinarith [show (0 : ℝ) ≤ (fieldAbs μ (-(1 : kˣ)) : ℝ) from NNReal.coe_nonneg _,
      show (fieldAbs μ (-(1 : kˣ)) : ℝ) * (fieldAbs μ (-(1 : kˣ)) : ℝ) = 1 by exact_mod_cast h]
  rw [← neg_one_mul, abs_mul, hh, one_mul]

private theorem invWeight_unit (u : kˣ) :
    invWeight μ (u : k) = ((fieldAbs μ u)⁻¹)^2 := by
  rw [invWeight, absZero_unit, ← ENNReal.coe_inv (abs_pos μ u).ne', ← ENNReal.coe_pow]
  rfl

private theorem equivariance_at_one {f : GL2 k → ℂ} (hf : inInduced μ 1 f)
    (g : GL2 k) (a b : kˣ) (t : k) :
    f (upperTriangular a b t * g) = fieldAbs μ (a / b) • f g := by
  convert hf.2 g a b t using 1
  norm_num [NNReal.smul_def, Complex.real_smul]

private theorem continuous_integrand {f : GL2 k → ℂ} (hf : inInduced μ 1 f) (g : GL2 k) :
    Continuous (intertwiningIntegrand f g) := by
  unfold intertwiningIntegrand
  exact hf.1.comp ((continuous_const.mul continuous_unipotent).mul continuous_const)

private theorem integrand_weyl {f : GL2 k → ℂ} (hf : inInduced μ 1 f)
    (g : GL2 k) (x : k) (hx : x ≠ 0) :
    intertwiningIntegrand f (w * g) x =
      invWeight μ x • intertwiningIntegrand f g (-x⁻¹) := by
  simp only [intertwiningIntegrand, ← mul_assoc (w * unipotent x), chart_weyl x hx,
    mul_assoc (upperTriangular _ _ _), equivariance_at_one μ hf]
  let u := Units.mk0 x hx
  change fieldAbs μ (-u⁻¹ / -u) • _ = invWeight μ (u : k) • _
  rw [invWeight_unit, div_eq_mul_inv, abs_mul, abs_inv, abs_neg, abs_neg, abs_inv, pow_two]

private theorem integral_dilation (a : kˣ) (F : k → ℂ) :
    (∫ x, F ((a : k) * x) ∂μ) = (fieldAbs μ a)⁻¹ • ∫ x, F x ∂μ := by
  have h := map_dilation μ a⁻¹
  simp only [Units.val_inv_eq_inv_val, inv_inv, abs_inv] at h
  rw [← (measurableEmbedding_mulLeft₀ a.ne_zero).integral_map, h,
    integral_smul_nnreal_measure]

private theorem intertwining_weyl [SecondCountableTopology k] [NullSingletonClass μ]
    {f : GL2 k → ℂ} (hf : inInduced μ 1 f) (g : GL2 k) :
    intertwiningAtOne μ f (w * g) = intertwiningAtOne μ f g := by
  let F : k → ℂ := fun x => intertwiningIntegrand f g (-x)
  have hF : Measurable F := ((continuous_integrand μ hf g).comp continuous_neg).measurable
  calc
    _ = ∫ x, invWeight μ x • F x⁻¹ ∂μ := by
      apply integral_congr_ae
      filter_upwards [μ.ae_ne (0 : k)] with x hx using integrand_weyl μ hf g x hx
    _ = ∫ x, F x ∂μ := integral_inversion μ F hF
    _ = _ := by
      have h := integral_dilation μ (-(1 : kˣ)) (intertwiningIntegrand f g)
      simpa [F, abs_neg, abs_one, intertwiningAtOne] using h

private theorem intertwining_triangular {f : GL2 k → ℂ} (hf : inInduced μ 1 f)
    (g : GL2 k) (a b : kˣ) (t : k) :
    intertwiningAtOne μ f (upperTriangular a b t * g) = intertwiningAtOne μ f g := by
  let F := intertwiningIntegrand f g
  let c := b / a
  have he (x : k) : intertwiningIntegrand f (upperTriangular a b t * g) x =
      fieldAbs μ c • F ((c : k) * x + t / (a : k)) := by
    simp only [intertwiningIntegrand, ← mul_assoc (w * unipotent x),
      chart_triangular, mul_assoc (upperTriangular b a 0), equivariance_at_one μ hf]
    have hh : (t + x * (b : k)) / (a : k) = (c : k) * x + t / (a : k) := by
      rw [show (c : k) = (b : k) / (a : k) from Units.val_div_eq_div_val b a]
      ring
    rw [hh]
    rfl
  unfold intertwiningAtOne
  simp_rw [he]
  have hscalar : (∫ x, fieldAbs μ c • F ((c : k) * x + t / (a : k)) ∂μ) =
      fieldAbs μ c • ∫ x, F ((c : k) * x + t / (a : k)) ∂μ :=
    integral_smul (fieldAbs μ c : ℝ) _
  rw [hscalar,
    integral_dilation μ c (fun x => F (x + t / (a : k))), smul_smul,
    mul_inv_cancel₀ (abs_pos μ c).ne', one_smul]
  exact integral_add_right_eq_self F (t / (a : k))

private theorem integrable_intertwining [SecondCountableTopology k] [NullSingletonClass μ]
    (hnd : ¬ DiscreteTopology k) {f : GL2 k → ℂ} (hf : inInduced μ 1 f)
    (g : GL2 k) : Integrable (intertwiningIntegrand f g) μ := by
  obtain ⟨C, D, hC, hD, hc⟩ := compact_reciprocals μ hnd
  let F : k → ℂ := D.indicator (fun x => intertwiningIntegrand f (w⁻¹ * g) (-x))
  have hFc : Continuous (fun x => intertwiningIntegrand f (w⁻¹ * g) (-x)) :=
    (continuous_integrand μ hf _).comp continuous_neg
  have hFm : Measurable F := hFc.measurable.indicator hD.measurableSet
  have hFi : Integrable F μ :=
    (hFc.continuousOn.integrableOn_compact hD).integrable_indicator hD.measurableSet
  have hi := (integrable_inversion μ F hFm hFi).indicator hC.measurableSet.compl
  have hj : IntegrableOn (intertwiningIntegrand f g) Cᶜ μ := by
    apply (integrable_indicator_iff hC.measurableSet.compl).mp
    apply hi.congr
    filter_upwards [μ.ae_ne (0 : k)] with x hx
    by_cases hxC : x ∈ C
    · simp [hxC]
    · have hD' := hc x hxC
      have hw := integrand_weyl μ hf (w⁻¹ * g) x hx
      rw [← mul_assoc, mul_inv_cancel, one_mul] at hw
      simp [hxC, F, hD', hw]
  have hiC : IntegrableOn (intertwiningIntegrand f g) C μ :=
    (continuous_integrand μ hf g).continuousOn.integrableOn_compact hC
  simpa using hiC.union hj

private theorem triangular_or_bruhat (g : GL2 k) :
    (∃ a b : kˣ, ∃ t : k, g = upperTriangular a b t) ∨
      ∃ a b : kˣ, ∃ t x : k, g = upperTriangular a b t * (w * unipotent x) := by
  let A : Matrix (Fin 2) (Fin 2) k := g
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have hA : A = !![a, b; c, d] := Matrix.eta_fin_two A
  have hdet : a * d - b * c ≠ 0 := by
    have h : Matrix.det A ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
    simpa only [Matrix.det_fin_two] using h
  by_cases hc : c = 0
  · have had : a * d ≠ 0 := by simpa [hc] using hdet
    have ha : a ≠ 0 := fun h => had (by simp [h])
    have hd : d ≠ 0 := fun h => had (by simp [h])
    left
    refine ⟨Units.mk0 a ha, Units.mk0 d hd, b, Units.ext ?_⟩
    change A = !![a, b; 0, d]
    rw [hA, hc]
  · right
    let q := -(a * d - b * c) / c
    have hq : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hdet) hc
    refine ⟨Units.mk0 q hq, Units.mk0 (-c) (neg_ne_zero.mpr hc), -a, d / c, Units.ext ?_⟩
    change A = !![q, -a; 0, -c] * (!![0, 1; -1, 0] * !![1, d / c; 0, 1])
    rw [hA]
    simp only [Matrix.mul_fin_two, zero_mul, mul_zero, zero_add, add_zero, mul_one,
      one_mul, neg_mul, mul_neg, neg_neg]
    have h₁ : q + a * (d / c) = b := by
      dsimp [q]
      field_simp
      <;> ring
    have h₂ : c * (d / c) = d := by field_simp
    rw [h₁, h₂]

private theorem intertwining_constant [SecondCountableTopology k] [NullSingletonClass μ]
    {f : GL2 k → ℂ} (hf : inInduced μ 1 f) (g : GL2 k) :
    intertwiningAtOne μ f g = intertwiningAtOne μ f 1 := by
  rcases triangular_or_bruhat g with ⟨a, b, t, rfl⟩ | ⟨a, b, t, x, rfl⟩
  · simpa only [mul_one] using intertwining_triangular μ hf 1 a b t
  · rw [intertwining_triangular μ hf, intertwining_weyl μ hf]
    simpa only [mul_one] using intertwining_triangular μ hf 1 1 1 x

end OMA.S_mo_450500

open OMA.S_mo_450500

theorem OMA.solution : type_of% @OMA.S_mo_450500.main := by
  intro k _ _ _ _ _ _ _ hnd μ _ hμ K hK f hf
  have := zero_not_isolated hnd
  have : SecondCountableTopology k := second_countable_field μ hnd
  have : NullSingletonClass μ := Measure.IsAddHaarMeasure.nullSingletonClass μ
  have hM : intertwiningAtOne μ f = fun _ => intertwiningAtOne μ f 1 :=
    funext (intertwining_constant μ hf)
  refine ⟨integrable_intertwining μ hnd hf, ?_⟩
  rw [hM]
  refine ⟨⟨continuous_const, ?_⟩, fun _ _ => rfl⟩
  intro g a b t
  norm_num
