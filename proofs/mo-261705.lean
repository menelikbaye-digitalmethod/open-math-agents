import OMAStatements.S_mo_261705

open Filter MeasureTheory OMA.S_mo_261705 Set
open scoped ENNReal InnerProductSpace NNReal Topology

private def points : Set ℝ := insert 0 (range (fun n : ℕ => (1 / 2 : ℝ) ^ n))

private def originPt : points := ⟨0, mem_insert _ _⟩

private noncomputable def point (n : ℕ) : points :=
  ⟨(1 / 2 : ℝ) ^ n, mem_insert_of_mem _ ⟨n, rfl⟩⟩

private theorem pow_limit : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

local instance : CompactSpace points :=
  isCompact_iff_compactSpace.mp pow_limit.isCompact_insert_range

local instance : Countable points := (countable_range (fun n : ℕ => (1 / 2 : ℝ) ^ n)).insert 0

private theorem point_limit : Tendsto point atTop (𝓝 originPt) :=
  tendsto_subtype_rng.2 pow_limit

private theorem originPt_ne_point (n : ℕ) : originPt ≠ point n := by
  intro h
  have heq : (0 : ℝ) = (1 / 2 : ℝ) ^ n := congrArg Subtype.val h
  exact (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n).ne' heq.symm

private noncomputable def ratio : ℝ≥0∞ := ((1 / 2 : ℝ≥0) : ℝ≥0∞)

private theorem ratio_pos : 0 < ratio := by
  exact ENNReal.coe_pos.mpr (by norm_num)

private theorem ratio_lt_one : ratio < 1 := by
  exact ENNReal.coe_lt_one_iff.mpr (by norm_num)

private noncomputable def mass : Measure points :=
  Measure.dirac originPt + Measure.sum (fun n : ℕ => ratio ^ n • Measure.dirac (point n))

local instance : IsFiniteMeasure mass where
  measure_univ_lt_top := by
    rw [mass, Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), Measure.smul_apply, smul_eq_mul, mul_one]
    rw [ENNReal.tsum_geometric, lt_top_iff_ne_top]
    exact ENNReal.add_ne_top.2 ⟨by simp, ENNReal.inv_ne_top.2 (tsub_pos_of_lt ratio_lt_one).ne'⟩

private theorem atom_pos (x : points) : 0 < mass {x} := by
  rcases (show (x : ℝ) ∈ insert 0 (range (fun n : ℕ => (1 / 2 : ℝ) ^ n)) from x.property) with
    hx | ⟨n, hx⟩
  · have hxc : x = originPt := Subtype.ext hx
    subst x
    rw [mass, Measure.add_apply, Measure.dirac_apply_of_mem (mem_singleton _)]
    exact zero_lt_one.trans_le le_self_add
  · have hxn : x = point n := Subtype.ext hx.symm
    subst x
    rw [mass, Measure.add_apply, Measure.sum_apply _ (measurableSet_singleton _)]
    apply (pos_iff_ne_zero.mpr (pow_ne_zero n ratio_pos.ne')).trans_le
    apply le_trans _ le_add_self
    apply le_trans _ (ENNReal.le_tsum n)
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_singleton _), smul_eq_mul, mul_one]

local instance : mass.IsOpenPosMeasure where
  open_pos _ _ hs := by
    obtain ⟨x, hx⟩ := hs
    exact ((atom_pos x).trans_le (measure_mono (singleton_subset_iff.mpr hx))).ne'

private theorem real_atom_pos (x : points) : 0 < mass.real {x} :=
  ENNReal.toReal_pos (atom_pos x).ne' (measure_ne_top _ _)

private theorem ae_at_atom {p : points → Prop} (hp : ∀ᵐ x ∂mass, p x) (x : points) : p x := by
  by_contra h
  have hle : mass {x} ≤ mass {y | ¬ p y} := measure_mono (singleton_subset_iff.mpr h)
  rw [ae_iff.mp hp] at hle
  exact (not_le_of_gt (atom_pos x)) hle

private noncomputable def identityFamily : SemigroupFamily mass :=
  fun _ => ContinuousLinearMap.id ℝ (L2 mass)

private theorem identity_energy (f g : L2 mass) : HasEnergy identityFamily f g 0 := by
  unfold HasEnergy
  simp only [identityFamily, ContinuousLinearMap.id_apply, sub_self, inner_zero_left, mul_zero]
  exact tendsto_const_nhds

private theorem identity_domain (f : L2 mass) : InFormDomain identityFamily f :=
  ⟨0, identity_energy f f⟩

private theorem identity_regular : IsRegularStronglyLocal identityFamily where
  at_zero := rfl
  at_add := by
    intro s t
    exact ContinuousLinearMap.ext fun _ => rfl
  continuous_orbit _ := continuous_const
  contraction _ _ := le_rfl
  symmetric _ _ _ := rfl
  submarkov _ _ h := h
  uniform_core := by
    have h : {g : C(points, ℝ) | InFormDomain identityFamily (ContinuousMap.toLp 2 mass ℝ g)} =
        univ := by
      ext g
      simp [identity_domain]
    rw [h]
    exact dense_univ
  energy_core := by
    intro f _ ε hε
    have hd : DenseRange (ContinuousMap.toLp 2 mass ℝ : C(points, ℝ) →L[ℝ] L2 mass) :=
      ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) ℝ mass ℝ (by simp)
    obtain ⟨g, hg⟩ := hd.exists_dist_lt f (lt_min zero_lt_one hε)
    have hnorm : ‖f - ContinuousMap.toLp 2 mass ℝ g‖ < min 1 ε := by
      simpa only [dist_eq_norm] using hg
    refine ⟨g, 0, identity_domain _, identity_energy _ _, ?_⟩
    have h₁ := hnorm.trans_le (min_le_left 1 ε)
    have h₂ := hnorm.trans_le (min_le_right 1 ε)
    have h₃ := norm_nonneg (f - ContinuousMap.toLp 2 mass ℝ g)
    nlinarith [mul_nonneg h₃ (sub_nonneg.mpr h₁.le)]
  strongly_local := by
    intro f g _ _ _ _ _ _ _ _ _ _
    exact identity_energy f g

private noncomputable def atomKernel : ℝ≥0 → points → points → ℝ := by
  classical
  exact fun _ x y => if x = y then (mass.real {x})⁻¹ else 0

private theorem atomKernel_row (t : ℝ≥0) (x : points) :
    atomKernel t x = ({x} : Set points).indicator (fun _ => (mass.real {x})⁻¹) := by
  classical
  funext y
  simp [atomKernel, Set.indicator, eq_comm]

private theorem atomKernel_integral (t : ℝ≥0) (x : points) (s : Set points) :
    (∫ y in s, atomKernel t x y ∂mass) = s.indicator (fun _ => (1 : ℝ)) x := by
  rw [atomKernel_row, integral_indicator (measurableSet_singleton x), integral_singleton,
    measureReal_def, Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : x ∈ s
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hx)]
    change mass.real {x} * (mass.real {x})⁻¹ = s.indicator (fun _ => (1 : ℝ)) x
    rw [mul_inv_cancel₀ (real_atom_pos x).ne', indicator_of_mem hx]
  · have he : ({x} : Set points) ∩ s = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hy⟩
      exact hx hy
    simp [he, hx]

private theorem atomKernel_valid : IsHeatKernel mass identityFamily atomKernel := by
  intro t _
  refine ⟨measurable_of_countable _, ?_, ?_, ?_⟩
  · intro x y
    classical
    by_cases h : x = y
    · rw [atomKernel, if_pos h]
      exact inv_nonneg.mpr (real_atom_pos x).le
    · simp [atomKernel, h]
  · exact Eventually.of_forall fun x => by
      rw [atomKernel_row]
      exact (integrable_const _).indicator (measurableSet_singleton x)
  · intro s hs
    change ∀ᵐ x ∂mass, (indicatorConstLp 2 hs (measure_ne_top mass s) (1 : ℝ)) x =
      ∫ y in s, atomKernel t x y ∂mass
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
      (hs := hs) (hμs := measure_ne_top mass s) (c := (1 : ℝ))] with x hx
    exact hx.trans (atomKernel_integral t x s).symm

private theorem kernel_singleton (q : ℝ≥0 → points → points → ℝ)
    (hq : IsHeatKernel mass identityFamily q) (x y : points) :
    mass.real {y} * q 1 x y = ({y} : Set points).indicator (fun _ => (1 : ℝ)) x := by
  have hs := measurableSet_singleton y
  have he := (hq 1 zero_lt_one).2.2.2 {y} hs
  change ∀ᵐ z ∂mass, (indicatorConstLp 2 hs (measure_ne_top mass {y}) (1 : ℝ)) z =
    ∫ w in {y}, q 1 z w ∂mass at he
  have hi := indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
    (hs := hs) (hμs := measure_ne_top mass {y}) (c := (1 : ℝ))
  calc
    mass.real {y} * q 1 x y = ∫ w in {y}, q 1 x w ∂mass :=
      (integral_singleton (q 1 x) y).symm
    _ = _ := (ae_at_atom he x).symm.trans (ae_at_atom hi x)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261705.main) := by
  intro h
  obtain ⟨q, hq, hc⟩ := h points mass identityFamily identity_regular ⟨atomKernel, atomKernel_valid⟩
  have off_diag (n : ℕ) : q 1 originPt (point n) = 0 := by
    have he := kernel_singleton q hq originPt (point n)
    rw [indicator_of_notMem (by simpa only [mem_singleton_iff] using originPt_ne_point n)] at he
    exact (mul_eq_zero.mp he).resolve_left (real_atom_pos _).ne'
  have hcont : Continuous (fun y => q 1 originPt y) :=
    (hc 1 zero_lt_one).comp (Continuous.prodMk_right originPt)
  have hlim : Tendsto (fun n => q 1 originPt (point n)) atTop (𝓝 (q 1 originPt originPt)) :=
    (hcont.tendsto originPt).comp point_limit
  have hzero : Tendsto (fun n => q 1 originPt (point n)) atTop (𝓝 0) := by
    simpa only [off_diag] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hd := kernel_singleton q hq originPt originPt
  rw [tendsto_nhds_unique hlim hzero] at hd
  simp at hd
