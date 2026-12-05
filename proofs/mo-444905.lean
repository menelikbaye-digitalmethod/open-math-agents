import OMAStatements.S_mo_444905
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open Set MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_444905

private theorem openStrip (t : ℝ) : IsOpen (strip t) := by
  exact (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.abs ((Real.smoothTransition.continuous.comp continuous_fst).add
      continuous_const))

private theorem smoothFlatten (t : ℝ) : ContDiff ℝ ∞ (flatten t) := by
  exact contDiff_fst.prodMk
    (((Real.smoothTransition.contDiff.comp contDiff_fst).add contDiff_const).mul contDiff_snd)

private theorem injectiveFlatten {t : ℝ} (ht : 0 < t) : Function.Injective (flatten t) := by
  intro x y he
  have hfst := congrArg (fun p : Plane ↦ p.1) he
  change x.1 = y.1 at hfst
  have hsnd := congrArg Prod.snd he
  change (Real.smoothTransition x.1 + t) * x.2 = (Real.smoothTransition y.1 + t) * y.2 at hsnd
  rw [← hfst] at hsnd
  have hp : Real.smoothTransition x.1 + t ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Real.smoothTransition.nonneg _) ht).ne'
  exact Prod.ext hfst (mul_left_cancel₀ hp hsnd)

private theorem imageFlatten {t : ℝ} (ht : 0 < t) : flatten t '' domain = strip t := by
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    have hp : 0 < Real.smoothTransition x.1 + t :=
      add_pos_of_nonneg_of_pos (Real.smoothTransition.nonneg _) ht
    have hb : |x.2| < 1 := abs_lt.mpr hy
    refine ⟨hx, ?_⟩
    change |(Real.smoothTransition x.1 + t) * x.2| < Real.smoothTransition x.1 + t
    rw [abs_mul, abs_of_pos hp]
    simpa using mul_lt_mul_of_pos_left hb hp
  · rintro ⟨hx, hy⟩
    have hp : 0 < Real.smoothTransition z.1 + t :=
      add_pos_of_nonneg_of_pos (Real.smoothTransition.nonneg _) ht
    refine ⟨(z.1, z.2 / (Real.smoothTransition z.1 + t)), ⟨hx, ?_⟩, Prod.ext rfl ?_⟩
    · apply abs_lt.mp
      rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp, one_mul]
      exact hy
    · change (Real.smoothTransition z.1 + t) * (z.2 / (Real.smoothTransition z.1 + t)) = z.2
      field_simp [hp.ne']

private theorem stripMono {t u : ℝ} (h : t ≤ u) : strip t ⊆ strip u := by
  rintro z ⟨hx, hy⟩
  exact ⟨hx, hy.trans_le (by linarith)⟩

private theorem stripFinite (t : ℝ) : volume (strip t) < ⊤ := by
  have hsub : strip t ⊆ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-(1+t)) (1+t) := by
    rintro z ⟨hx, hy⟩
    exact ⟨hx, abs_lt.mp (hy.trans_le (by linarith [Real.smoothTransition.le_one z.1]))⟩
  apply (measure_mono hsub).trans_lt
  change ((volume : Measure ℝ).prod volume) (Ioo (-2 : ℝ) 2 ×ˢ Ioo (-(1+t)) (1+t)) < ⊤
  rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem sliceBand {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    volume (Prod.mk x ⁻¹' (strip t \ strip 0)) ≤
      (Ioo (-2 : ℝ) 2).indicator (fun _ ↦ ENNReal.ofReal (2*t)) x := by
  by_cases hx : x ∈ Ioo (-2 : ℝ) 2
  · rw [indicator_of_mem hx]
    let g := Real.smoothTransition x
    have hsub : Prod.mk x ⁻¹' (strip t \ strip 0) ⊆ Ioc (-(g+t)) (-g) ∪ Ico g (g+t) := by
      rintro y ⟨⟨_, hy⟩, hn⟩
      have hn' : ¬ |y| < g := fun h ↦ hn ⟨hx, by simpa using h⟩
      change |y| < g + t at hy
      obtain hyneg | hypos := le_or_gt y 0
      · left
        refine ⟨(abs_lt.mp hy).1, ?_⟩
        rw [abs_of_nonpos hyneg] at hn'
        linarith [le_of_not_gt hn']
      · right
        refine ⟨?_, (abs_lt.mp hy).2⟩
        rw [abs_of_pos hypos] at hn'
        exact le_of_not_gt hn'
    calc
      _ ≤ volume (Ioc (-(g+t)) (-g) ∪ Ico g (g+t)) := measure_mono hsub
      _ ≤ volume (Ioc (-(g+t)) (-g)) + volume (Ico g (g+t)) := measure_union_le _ _
      _ = ENNReal.ofReal (2*t) := by
        have hleft : -g - -(g+t) = t := by ring
        have hright : g+t-g = t := by ring
        rw [Real.volume_Ioc, Real.volume_Ico, hleft, hright, ← ENNReal.ofReal_add ht ht]
        congr 1
        ring
  · rw [indicator_of_notMem hx]
    have hzero : Prod.mk x ⁻¹' (strip t \ strip 0) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      rintro y ⟨⟨hy, _⟩, _⟩
      exact hx hy
    rw [hzero, measure_empty]

private theorem bandMass {t : ℝ} (ht : 0 ≤ t) :
    volume (strip t \ strip 0) ≤ ENNReal.ofReal (8*t) := by
  change ((volume : Measure ℝ).prod volume) (strip t \ strip 0) ≤ _
  rw [Measure.prod_apply ((openStrip t).measurableSet.diff (openStrip 0).measurableSet)]
  refine (lintegral_mono (sliceBand ht)).trans_eq ?_
  rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)*t)]
  congr 1
  ring

private def vertical : Plane →L[ℝ] Plane :=
  (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem flattenShift (t : ℝ) :
    flatten t = fun x ↦ flatten 0 x + t • vertical x := by
  funext x
  simp [flatten, vertical, add_mul, smul_eq_mul]

private theorem derivShift (t : ℝ) (x : Plane) :
    fderiv ℝ (flatten t) x - fderiv ℝ (flatten 0) x = t • vertical := by
  have hf := ((smoothFlatten 0).differentiable (by simp) x).hasFDerivAt
  have hv : HasFDerivAt (fun y : Plane ↦ t • vertical y) (t • vertical) x :=
    vertical.hasFDerivAt.const_smul t
  have he : fderiv ℝ (flatten t) x = fderiv ℝ (flatten 0) x + t • vertical := by
    rw [flattenShift t]
    exact (hf.add hv).fderiv
  rw [he, add_sub_cancel_left]

private theorem positiveStrip : 0 < volume (strip 0) := by
  have hsub : Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1 ⊆ strip 0 := by
    rintro z ⟨hx, hy⟩
    refine ⟨⟨by linarith [hx.1], hx.2⟩, ?_⟩
    rw [Real.smoothTransition.one_of_one_le hx.1.le, add_zero]
    exact abs_lt.mpr hy
  apply lt_of_lt_of_le _ (measure_mono hsub)
  change 0 < ((volume : Measure ℝ).prod volume) (Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1)
  rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num))
    (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num))

private theorem supportMiss : ∃ z, z ∈ flatten 0 '' domain ∧
    z ∉ ((volume : Measure Plane).restrict (strip 0)).support := by
  refine ⟨(-1, 0), ⟨(-1, 0), ?_, by simp [flatten]⟩, ?_⟩
  · change ((-2 : ℝ) < -1 ∧ (-1 : ℝ) < 2) ∧ ((-1 : ℝ) < 0 ∧ (0 : ℝ) < 1)
    norm_num
  · have hsub : strip 0 ⊆ {x : Plane | 0 ≤ x.1} := by
      rintro x ⟨_, hx⟩
      change 0 ≤ x.1
      by_contra! hneg
      rw [Real.smoothTransition.zero_of_nonpos hneg.le, add_zero] at hx
      exact (not_lt_of_ge (abs_nonneg _)) hx
    have hclosed : IsClosed {x : Plane | 0 ≤ x.1} := isClosed_le continuous_const continuous_fst
    have h := (Measure.support_restrict_subset (μ := (volume : Measure Plane))
      (s := strip 0)).trans (inter_subset_left.trans (closure_minimal hsub hclosed))
    intro hz
    have hz' : (0 : ℝ) ≤ -1 := h hz
    norm_num at hz'

end OMA.S_mo_444905

open OMA.S_mo_444905

theorem OMA.solution : type_of% @OMA.S_mo_444905.main := by
  refine ⟨isOpen_Ioo.prod isOpen_Ioo, ?_,
    fun t ↦ ⟨openStrip t, smoothFlatten t⟩, ?_, ?_, ?_, positiveStrip, supportMiss⟩
  · exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).isConnected ⟨(0,0), by norm_num [domain]⟩
  · exact fun t ht ↦ ⟨injectiveFlatten ht, imageFlatten ht, stripMono ht.le, bandMass ht.le⟩
  · exact fun t _ ↦ stripFinite t
  · refine ⟨1 + ‖vertical‖, by positivity, ?_⟩
    intro t ht x hx
    have hy : |x.2| ≤ 1 := (abs_lt.mpr hx.2).le
    constructor
    · rw [flattenShift t]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      have hproj : ‖vertical x‖ ≤ 1 := by
        change ‖((0 : ℝ), x.2)‖ ≤ 1
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs]
        exact hy
      calc
        t * ‖vertical x‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hproj ht
        _ ≤ (1 + ‖vertical‖) * t := by nlinarith [mul_nonneg ht (norm_nonneg vertical)]
    · rw [derivShift, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      nlinarith
