import OMAStatements.S_mo_208488
import Mathlib

namespace OMA.P208488

open BoxIntegral MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

/-! ### The pointwise step -/

lemma cwa_left {X : Type*} [TopologicalSpace X] (D1 D2 s : Set X) (f : X → ℝ) (p : X)
    (h1 : ContinuousWithinAt (D1.indicator f) s p) (hne : D1.indicator f p ≠ 0) :
    ContinuousWithinAt ((D1 ∪ D2).indicator f) s p := by
  have hev : ∀ᶠ q in 𝓝[s] p, D1.indicator f q ≠ 0 := Filter.Tendsto.eventually_ne h1 hne
  have hp : p ∈ D1 := by
    by_contra h
    exact hne (indicator_of_notMem h f)
  refine h1.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev] with q hq
    have hq1 : q ∈ D1 := by
      by_contra h
      exact hq (indicator_of_notMem h f)
    rw [indicator_of_mem hq1, indicator_of_mem (Set.mem_union_left D2 hq1)]
  · rw [indicator_of_mem hp, indicator_of_mem (Set.mem_union_left D2 hp)]

lemma cwa_union {X : Type*} [TopologicalSpace X] (D1 D2 s : Set X) (f : X → ℝ) (p : X)
    (h1 : ContinuousWithinAt (D1.indicator f) s p)
    (h2 : ContinuousWithinAt (D2.indicator f) s p) :
    ContinuousWithinAt ((D1 ∪ D2).indicator f) s p := by
  by_cases a : D1.indicator f p ≠ 0
  · exact cwa_left D1 D2 s f p h1 a
  by_cases b : D2.indicator f p ≠ 0
  · rw [union_comm]
    exact cwa_left D2 D1 s f p h2 b
  push_neg at a b
  have hg : (D1 ∪ D2).indicator f p = 0 := by
    by_cases hp1 : p ∈ D1
    · rw [indicator_of_mem (Set.mem_union_left D2 hp1)]
      rwa [indicator_of_mem hp1] at a
    by_cases hp2 : p ∈ D2
    · rw [indicator_of_mem (Set.mem_union_right D1 hp2)]
      rwa [indicator_of_mem hp2] at b
    · exact indicator_of_notMem (fun h => h.elim hp1 hp2) f
  unfold ContinuousWithinAt at h1 h2 ⊢
  rw [hg]
  rw [a] at h1
  rw [b] at h2
  refine tendsto_def.2 fun U hU => ?_
  filter_upwards [tendsto_def.1 h1 U hU, tendsto_def.1 h2 U hU] with q hq1 hq2
  show (D1 ∪ D2).indicator f q ∈ U
  by_cases hq : q ∈ D1
  · rw [indicator_of_mem (Set.mem_union_left D2 hq)]
    have : D1.indicator f q ∈ U := hq1
    rwa [indicator_of_mem hq] at this
  by_cases hq' : q ∈ D2
  · rw [indicator_of_mem (Set.mem_union_right D1 hq')]
    have : D2.indicator f q ∈ U := hq2
    rwa [indicator_of_mem hq'] at this
  · rw [indicator_of_notMem (fun h => h.elim hq hq') f]
    exact mem_of_mem_nhds hU

/-! ### Riemann integrable functions are continuous almost everywhere -/

variable {n : ℕ}

/-- The weight of a box. -/
noncomputable def w (J : Box (Fin n)) : ℝ := (volume : Measure (Fin n → ℝ)).toBoxAdditive J

lemma w_nonneg (J : Box (Fin n)) : 0 ≤ w J := by
  unfold w
  rw [Measure.toBoxAdditive_apply]
  exact measureReal_nonneg

/-- Change the tags on the boxes of `B`. -/
noncomputable def retag {I : Box (Fin n)} (π : TaggedPrepartition I) (B : Finset (Box (Fin n)))
    (a : Box (Fin n) → Fin n → ℝ) (hB : B ⊆ π.boxes) (ha : ∀ J ∈ B, a J ∈ Box.Icc J) :
    TaggedPrepartition I :=
  { toPrepartition := π.toPrepartition
    tag := fun J => if J ∈ B then a J else π.tag J
    tag_mem_Icc := fun J => by
      classical
      by_cases hJ : J ∈ B
      · rw [if_pos hJ]
        exact Box.le_iff_Icc.1 (π.le_of_mem (hB hJ)) (ha J hJ)
      · rw [if_neg hJ]
        exact π.tag_mem_Icc J }

lemma retag_mem {I : Box (Fin n)} (π : TaggedPrepartition I) (B : Finset (Box (Fin n)))
    (a : Box (Fin n) → Fin n → ℝ) (hB : B ⊆ π.boxes) (ha : ∀ J ∈ B, a J ∈ Box.Icc J)
    (c : ℝ≥0) (r : (Fin n → ℝ) → Ioi (0 : ℝ)) (hr : ∀ x, r x = r 0)
    (hsub : ∀ J ∈ π, Box.Icc J ⊆ closedBall (π.tag J) ((r 0 : ℝ) / 2))
    (hH : π.IsHenstock) :
    IntegrationParams.Riemann.MemBaseSet I c r (retag π B a hB ha) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J hJ
    have hJ' : J ∈ π := hJ
    show Box.Icc J ⊆ closedBall (if J ∈ B then a J else π.tag J)
      (r (if J ∈ B then a J else π.tag J))
    rw [hr]
    have hpos : (0 : ℝ) < r 0 := (r 0).2
    by_cases hJB : J ∈ B
    · rw [if_pos hJB]
      intro x hx
      have h1 := hsub J hJ' hx
      have h2 := hsub J hJ' (ha J hJB)
      rw [mem_closedBall] at h1 h2 ⊢
      have := dist_triangle_right x (a J) (π.tag J)
      linarith
    · rw [if_neg hJB]
      intro x hx
      have h1 := hsub J hJ' hx
      rw [mem_closedBall] at h1 ⊢
      linarith
  · intro _ J hJ
    have hJ' : J ∈ π := hJ
    show (if J ∈ B then a J else π.tag J) ∈ Box.Icc J
    by_cases hJB : J ∈ B
    · rw [if_pos hJB]
      exact ha J hJB
    · rw [if_neg hJB]
      exact hH J hJ'
  · intro h
    exact absurd h (by simp [IntegrationParams.Riemann])
  · intro h
    exact absurd h (by simp [IntegrationParams.Riemann])

/-- The oscillation estimate. -/
lemma key (I : Box (Fin n)) (h : (Fin n → ℝ) → ℝ)
    (hI : Integrable I IntegrationParams.Riemann h BoxAdditiveMap.volume)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ π : TaggedPrepartition I, π.IsPartition ∧
      ∀ B : Finset (Box (Fin n)), B ⊆ π.boxes → ∀ d : ℝ,
        (∀ J ∈ B, ∃ a ∈ Box.Icc J, ∃ b ∈ Box.Icc J, d ≤ h a - h b) →
        d * ∑ J ∈ B, w J ≤ 2 * ε := by
  obtain ⟨y, hy⟩ := hI
  obtain ⟨r, hr, H⟩ := (hasIntegral_iff.1 hy) ε hε
  set c : ℝ≥0 := I.distortion with hc
  have hrc : ∀ x, r c x = r c 0 := hr c rfl
  have hpos : (0 : ℝ) < r c 0 := (r c 0).2
  let r' : (Fin n → ℝ) → Ioi (0 : ℝ) := fun _ => ⟨(r c 0 : ℝ) / 2, half_pos hpos⟩
  obtain ⟨π, hπ, hp⟩ := IntegrationParams.Riemann.exists_memBaseSet_isPartition I (le_refl c) r'
  refine ⟨π, hp, ?_⟩
  intro B hB d hbad
  have hbad' : ∀ J, ∃ a b, J ∈ B → a ∈ Box.Icc J ∧ b ∈ Box.Icc J ∧ d ≤ h a - h b := by
    intro J
    by_cases hJ : J ∈ B
    · obtain ⟨a, ha, b, hb, hab⟩ := hbad J hJ
      exact ⟨a, b, fun _ => ⟨ha, hb, hab⟩⟩
    · exact ⟨0, 0, fun hJ' => absurd hJ' hJ⟩
  choose a b hab using hbad'
  have hsub : ∀ J ∈ π, Box.Icc J ⊆ closedBall (π.tag J) ((r c 0 : ℝ) / 2) :=
    fun J hJ => hπ.isSubordinate J hJ
  have hH : π.IsHenstock := hπ.isHenstock rfl
  have ha : ∀ J ∈ B, a J ∈ Box.Icc J := fun J hJ => (hab J hJ).1
  have hb : ∀ J ∈ B, b J ∈ Box.Icc J := fun J hJ => (hab J hJ).2.1
  have m1 := retag_mem π B a hB ha c (r c) hrc hsub hH
  have m2 := retag_mem π B b hB hb c (r c) hrc hsub hH
  have e1 := H c (retag π B a hB ha) m1 hp
  have e2 := H c (retag π B b hB hb) m2 hp
  have e3 : integralSum h BoxAdditiveMap.volume (retag π B a hB ha)
      - integralSum h BoxAdditiveMap.volume (retag π B b hB hb) ≤ 2 * ε := by
    rw [Real.dist_eq] at e1 e2
    have := abs_le.1 e1
    have := abs_le.1 e2
    linarith
  have e4 : integralSum h BoxAdditiveMap.volume (retag π B a hB ha)
      - integralSum h BoxAdditiveMap.volume (retag π B b hB hb)
      = ∑ J ∈ π.boxes, w J * (h (if J ∈ B then a J else π.tag J)
          - h (if J ∈ B then b J else π.tag J)) := by
    show (∑ J ∈ π.boxes, BoxAdditiveMap.volume J (h (if J ∈ B then a J else π.tag J)))
      - (∑ J ∈ π.boxes, BoxAdditiveMap.volume J (h (if J ∈ B then b J else π.tag J))) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    unfold BoxAdditiveMap.volume w
    rw [BoxAdditiveMap.toSMul_apply, BoxAdditiveMap.toSMul_apply, smul_eq_mul, smul_eq_mul]
    ring
  calc d * ∑ J ∈ B, w J = ∑ J ∈ B, w J * d := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun J _ => mul_comm _ _
    _ ≤ ∑ J ∈ B, w J * (h (if J ∈ B then a J else π.tag J)
          - h (if J ∈ B then b J else π.tag J)) := by
        refine Finset.sum_le_sum fun J hJ => ?_
        rw [if_pos hJ, if_pos hJ]
        exact mul_le_mul_of_nonneg_left (hab J hJ).2.2 (w_nonneg J)
    _ ≤ ∑ J ∈ π.boxes, w J * (h (if J ∈ B then a J else π.tag J)
          - h (if J ∈ B then b J else π.tag J)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hB fun J _ hJ => ?_
        rw [if_neg hJ, if_neg hJ, sub_self, mul_zero]
    _ ≤ 2 * ε := by rw [← e4]; exact e3

lemma isOpen_boxIoo (J : Box (Fin n)) : IsOpen (Box.Ioo J) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

lemma vol_Icc (J : Box (Fin n)) :
    (volume : Measure (Fin n → ℝ)) (Box.Icc J) = ENNReal.ofReal (w J) := by
  unfold w
  rw [Measure.toBoxAdditive_apply, measureReal_def,
    ENNReal.ofReal_toReal (J.measure_coe_lt_top volume).ne]
  exact (measure_congr (Box.coe_ae_eq_Icc J)).symm

lemma vol_bdry (J : Box (Fin n)) :
    (volume : Measure (Fin n → ℝ)) (Box.Icc J \ Box.Ioo J) = 0 :=
  ae_le_set.1 (Box.Ioo_ae_eq_Icc (I := J)).symm.le

/-- The set of points of oscillation at least `d` is null. -/
lemma null_osc (I : Box (Fin n)) (h : (Fin n → ℝ) → ℝ)
    (hI : Integrable I IntegrationParams.Riemann h BoxAdditiveMap.volume)
    (d : ℝ) (hd : 0 < d) :
    (volume : Measure (Fin n → ℝ)) {x | x ∈ Box.Icc I ∧ ∀ δ > 0, ∃ y ∈ Box.Icc I,
      dist y x < δ ∧ d ≤ |h y - h x|} = 0 := by
  classical
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) bot_le
  rw [zero_add]
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  obtain ⟨π, hp, hkey⟩ := key I h hI (η * d / 2) (by positivity)
  set B : Finset (Box (Fin n)) :=
    π.boxes.filter (fun J => ∃ a ∈ Box.Icc J, ∃ b ∈ Box.Icc J, d ≤ h a - h b) with hBdef
  have hB : B ⊆ π.boxes := Finset.filter_subset _ _
  have hsum : ∑ J ∈ B, w J ≤ η := by
    have := hkey B hB d (fun J hJ => (Finset.mem_filter.1 hJ).2)
    have h2 : d * ∑ J ∈ B, w J ≤ d * η := by linarith
    exact le_of_mul_le_mul_left h2 hd
  have hcover : {x | x ∈ Box.Icc I ∧ ∀ δ > 0, ∃ y ∈ Box.Icc I,
      dist y x < δ ∧ d ≤ |h y - h x|} ⊆
      ((⋃ J ∈ B, Box.Icc J) ∪ (⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J)))
        ∪ (Box.Icc I \ Box.Ioo I) := by
    rintro x ⟨hxI, hosc⟩
    by_cases hx : x ∈ Box.Ioo I
    swap
    · exact Or.inr ⟨hxI, hx⟩
    left
    obtain ⟨J, hJ, hxJ⟩ := hp x (Box.Ioo_subset_coe I hx)
    have hJ' : J ∈ π.boxes := hJ
    by_cases hxo : x ∈ Box.Ioo J
    swap
    · right
      exact mem_biUnion hJ' ⟨Box.coe_subset_Icc hxJ, hxo⟩
    left
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_boxIoo J) x hxo
    obtain ⟨y, _, hyx, hy⟩ := hosc δ hδ
    have hyJ : y ∈ Box.Icc J := Box.Ioo_subset_Icc J (hball (mem_ball.2 hyx))
    have hxJ' : x ∈ Box.Icc J := Box.coe_subset_Icc hxJ
    have hJB : J ∈ B := by
      refine Finset.mem_filter.2 ⟨hJ', ?_⟩
      rcases le_abs.1 hy with h1 | h1
      · exact ⟨y, hyJ, x, hxJ', h1⟩
      · exact ⟨x, hxJ', y, hyJ, by linarith⟩
    exact mem_biUnion (Finset.mem_coe.2 hJB) hxJ'
  calc (volume : Measure (Fin n → ℝ)) _ ≤ volume (((⋃ J ∈ B, Box.Icc J)
        ∪ (⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J))) ∪ (Box.Icc I \ Box.Ioo I)) :=
        measure_mono hcover
    _ ≤ (volume (⋃ J ∈ B, Box.Icc J)
        + volume (⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J))) + volume (Box.Icc I \ Box.Ioo I) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = volume (⋃ J ∈ B, Box.Icc J) := by
        have : (volume : Measure (Fin n → ℝ)) (⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J)) = 0 :=
          (measure_biUnion_null_iff (Finset.countable_toSet π.boxes)).2 fun J _ => vol_bdry J
        rw [this, vol_bdry, add_zero, add_zero]
    _ ≤ ∑ J ∈ B, volume (Box.Icc J) := measure_biUnion_finset_le _ _
    _ = ∑ J ∈ B, ENNReal.ofReal (w J) := Finset.sum_congr rfl fun J _ => vol_Icc J
    _ = ENNReal.ofReal (∑ J ∈ B, w J) :=
        (ENNReal.ofReal_sum_of_nonneg fun J _ => w_nonneg J).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hsum
    _ = η := ENNReal.ofReal_coe_nnreal

lemma ae_cont (I : Box (Fin n)) (h : (Fin n → ℝ) → ℝ)
    (hI : Integrable I IntegrationParams.Riemann h BoxAdditiveMap.volume) :
    ∀ᵐ x ∂((volume : Measure (Fin n → ℝ)).restrict (Box.Icc I)),
      ContinuousWithinAt h (Box.Icc I) x := by
  rw [ae_restrict_iff' I.measurableSet_Icc, ae_iff]
  have hsub : {x | ¬(x ∈ Box.Icc I → ContinuousWithinAt h (Box.Icc I) x)} ⊆
      ⋃ k : ℕ, {x | x ∈ Box.Icc I ∧ ∀ δ > 0, ∃ y ∈ Box.Icc I,
        dist y x < δ ∧ 1 / ((k : ℝ) + 1) ≤ |h y - h x|} := by
    intro x hx
    simp only [mem_setOf_eq, Classical.not_imp] at hx
    obtain ⟨hxI, hnc⟩ := hx
    rw [Metric.continuousWithinAt_iff] at hnc
    push_neg at hnc
    obtain ⟨ε, hε, hnc⟩ := hnc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨k, hxI, fun δ hδ => ?_⟩
    obtain ⟨y, hy, hyx, hd⟩ := hnc δ hδ
    rw [Real.dist_eq] at hd
    exact ⟨y, hy, hyx, hk.le.trans hd⟩
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun k => null_osc I h hI _ (by positivity)

end OMA.P208488

theorem OMA.solution : type_of% @OMA.S_mo_208488.main := by
  intro n I D1 D2 f _ _ hb h1 h2
  obtain ⟨C, hC⟩ := hb
  have hbd : ∃ C' : ℝ, ∀ x ∈ BoxIntegral.Box.Icc I, ‖(D1 ∪ D2).indicator f x‖ ≤ C' := by
    refine ⟨|C|, fun x _ => ?_⟩
    by_cases hx : x ∈ D1 ∪ D2
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
      exact (hC x hx).trans (le_abs_self C)
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact abs_nonneg C
  refine BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt _ hbd MeasureTheory.volume ?_
  filter_upwards [OMA.P208488.ae_cont I _ h1, OMA.P208488.ae_cont I _ h2] with x a b
  exact OMA.P208488.cwa_union D1 D2 _ f x a b
