import OMAStatements.S_mo_461964
import Mathlib

namespace OMA.P_mo_461964

open Set Filter MeasureTheory OMA.S_mo_461964
open scoped ENNReal

noncomputable section

private abbrev timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

private theorem time_integrable {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hf : MemLp f 2 (timeMeasure T)) : IntervalIntegrable f volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  change Integrable f (timeMeasure T)
  exact hf.integrable (by norm_num)

private theorem primitive_continuous {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hf : IntervalIntegrable f volume 0 T) (a : E) :
    ContinuousOn (primitive a f) (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  change ContinuousOn (fun t => a + ∫ s in 0..t, f s) (Icc 0 T)
  exact continuousOn_const.add hc

private theorem memLp_bilinear (B : E →L[ℝ] F →L[ℝ] G) {T : ℝ}
    {f : ℝ → E} {v : ℝ → F} (hf : MemLp f 2 (timeMeasure T))
    (hv : ContinuousOn v (Icc 0 T)) : MemLp (fun t => B (f t) (v t)) 2 (timeMeasure T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hvm : AEStronglyMeasurable v (timeMeasure T) :=
    (hv.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hB : Continuous (fun p : E × F => B p.1 p.2) := by fun_prop
  refine hf.of_le_mul (c := ‖B‖ * M)
    (hB.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hvm)) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
    with t ht
  calc
    ‖B (f t) (v t)‖ ≤ ‖B‖ * ‖f t‖ * ‖v t‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * ‖f t‖ * M :=
      mul_le_mul_of_nonneg_left (hM t (Ioc_subset_Icc_self ht)) (by positivity)
    _ = (‖B‖ * M) * ‖f t‖ := by ring

private theorem restrict_Iic_time {T t : ℝ} (ht : t ∈ Ioc 0 T) :
    (timeMeasure T).restrict (Iic t) = timeMeasure t := by
  unfold timeMeasure
  rw [Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_Iic, mem_Ioc]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩

private theorem restrict_Iio_time {T t : ℝ} (ht : t ∈ Ioc 0 T) :
    (timeMeasure T).restrict (Iio t) = timeMeasure t := by
  unfold timeMeasure
  rw [Measure.restrict_restrict measurableSet_Iio, ← restrict_Ioo_eq_restrict_Ioc]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans ht.2⟩⟩

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

-- Split the square of integration into the two time orderings.
private theorem triangular_integrals (B : E →L[ℝ] F →L[ℝ] G) {T : ℝ}
    (hT : 0 ≤ T) {f : ℝ → E} {g : ℝ → F}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    (∫ t in 0..T, B (f t) (∫ s in 0..t, g s)) +
      (∫ t in 0..T, B (∫ s in 0..t, f s) (g t)) =
      B (∫ s in 0..T, f s) (∫ s in 0..T, g s) := by
  let ν := timeMeasure T
  let lower : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let K : ℝ × ℝ → G := fun p => B (f p.1) (g p.2)
  have hLower : MeasurableSet lower := measurableSet_le measurable_snd measurable_fst
  have hK : Integrable K (ν.prod ν) :=
    hf.left.op_fst_snd (by fun_prop) ⟨‖B‖, B.le_opNorm₂⟩ hg.left
  have hK₁ : Integrable (lower.indicator K) (ν.prod ν) := hK.indicator hLower
  have hK₂ : Integrable (lowerᶜ.indicator K) (ν.prod ν) := hK.indicator hLower.compl
  have h₁ : (∫ p, lower.indicator K p ∂ν.prod ν) =
      ∫ t, B (f t) (∫ s in 0..t, g s) ∂ν := by
    rw [integral_prod _ hK₁]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := 0) (b := T))] with t ht
    have he : (fun s => lower.indicator K (t, s)) =
        (Iic t).indicator (fun s => B (f t) (g s)) := by
      funext s
      simp [Set.indicator, lower, K]
    rw [he, integral_indicator measurableSet_Iic, show ν.restrict (Iic t) = timeMeasure t from
      restrict_Iic_time ht, intervalIntegral.integral_of_le ht.1.le]
    exact (B (f t)).integral_comp_comm
      (hg.mono_set (by rw [uIcc_of_le ht.1.le, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)).left
  have h₂ : (∫ p, lowerᶜ.indicator K p ∂ν.prod ν) =
      ∫ t, B (∫ s in 0..t, f s) (g t) ∂ν := by
    rw [integral_prod_symm _ hK₂]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := 0) (b := T))] with t ht
    have he : (fun s => lowerᶜ.indicator K (s, t)) =
        (Iio t).indicator (fun s => B (f s) (g t)) := by
      funext s
      simp [Set.indicator, lower, K, not_le]
    rw [he, integral_indicator measurableSet_Iio, show ν.restrict (Iio t) = timeMeasure t from
      restrict_Iio_time ht, intervalIntegral.integral_of_le ht.1.le]
    exact (B.flip (g t)).integral_comp_comm
      (hf.mono_set (by rw [uIcc_of_le ht.1.le, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)).left
  simp only [intervalIntegral.integral_of_le hT]
  change (∫ t, B (f t) (∫ s in 0..t, g s) ∂ν) +
      (∫ t, B (∫ s in 0..t, f s) (g t) ∂ν) = B (∫ s, f s ∂ν) (∫ s, g s ∂ν)
  rw [← h₁, ← h₂, ← integral_add hK₁ hK₂, ← integral_prod_bilin B hf.left hg.left]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ lower <;> simp [Set.indicator, hp, K]

private theorem primitive_product (B : E →L[ℝ] F →L[ℝ] G) {T : ℝ}
    (hT : 0 ≤ T) (a : E) (b : F) {f : ℝ → E} {g : ℝ → F}
    (hf : MemLp f 2 (timeMeasure T)) (hg : MemLp g 2 (timeMeasure T)) :
    let u := primitive a f
    let v := primitive b g
    MemLp (fun t => B (f t) (v t)) 2 (timeMeasure T) ∧
      MemLp (fun t => B (u t) (g t)) 2 (timeMeasure T) ∧
      B (u T) (v T) = B (u 0) (v 0) +
        ∫ t in 0..T, (B (f t) (v t) + B (u t) (g t)) := by
  dsimp only
  have hif := time_integrable hT hf
  have hig := time_integrable hT hg
  have hLf := memLp_bilinear B hf (primitive_continuous hT hig b)
  have hRg : MemLp (fun t => B (primitive a f t) (g t)) 2 (timeMeasure T) :=
    memLp_bilinear B.flip hg (primitive_continuous hT hif a)
  have hl₀ : MemLp (fun t => B (f t) (∫ s in 0..t, g s)) 2 (timeMeasure T) := by
    simpa [primitive] using memLp_bilinear B hf (primitive_continuous hT hig (0 : F))
  have hr₀ : MemLp (fun t => B (∫ s in 0..t, f s) (g t)) 2 (timeMeasure T) := by
    simpa [primitive] using memLp_bilinear B.flip hg (primitive_continuous hT hif (0 : E))
  have hconstL : IntervalIntegrable (fun t => B (f t) b) volume 0 T :=
    ⟨(B.flip b).integrable_comp hif.left, (B.flip b).integrable_comp hif.right⟩
  have hconstR : IntervalIntegrable (fun t => B a (g t)) volume 0 T :=
    ⟨(B a).integrable_comp hig.left, (B a).integrable_comp hig.right⟩
  refine ⟨hLf, hRg, ?_⟩
  rw [intervalIntegral.integral_add (time_integrable hT hLf) (time_integrable hT hRg)]
  simp only [primitive, intervalIntegral.integral_same, add_zero, map_add, ContinuousLinearMap.add_apply]
  rw [intervalIntegral.integral_add hconstL (time_integrable hT hl₀),
    intervalIntegral.integral_add hconstR (time_integrable hT hr₀)]
  have hl : (∫ t in 0..T, B (f t) b) = B (∫ t in 0..T, f t) b :=
    (B.flip b).intervalIntegral_comp_comm hif
  have hr : (∫ t in 0..T, B a (g t)) = B a (∫ t in 0..T, g t) :=
    (B a).intervalIntegral_comp_comm hig
  rw [hl, hr, ← triangular_integrals B hT hif hig]
  abel

end

end OMA.P_mo_461964

open OMA.S_mo_461964 OMA.P_mo_461964 Set MeasureTheory in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_461964.main := by
  intro n Ω _ T hT a b du dv hdu hdv
  dsimp only
  obtain ⟨hl, hr, hprod⟩ := primitive_product (spatialMul Ω) hT.le a b hdu hdv
  refine ⟨⟨hl.add hr, ?_⟩, ?_⟩
  · intro t ht
    have hmon : timeMeasure t ≤ timeMeasure T := Measure.restrict_mono
      (Ioc_subset_Ioc_right ht.2) le_rfl
    exact (primitive_product (spatialMul Ω) ht.1 a b
      (hdu.mono_measure hmon) (hdv.mono_measure hmon)).2.2
  · let B := spatialMul Ω
    let u := primitive a du
    let v := primitive b dv
    let L := ∫ t in 0..T, B (du t) (v t)
    let R := ∫ t in 0..T, B (u t) (dv t)
    change L = B (u T) (v T) - B (u 0) (v 0) - R
    have hsplit : (∫ t in 0..T, B (du t) (v t) + B (u t) (dv t)) = L + R :=
      intervalIntegral.integral_add (time_integrable hT.le hl) (time_integrable hT.le hr)
    have hsum : B (u T) (v T) = B (u 0) (v 0) + (L + R) :=
      hprod.trans (congrArg (B (u 0) (v 0) + ·) hsplit)
    calc
      L = (B (u 0) (v 0) + (L + R)) - B (u 0) (v 0) - R := by abel
      _ = B (u T) (v T) - B (u 0) (v 0) - R :=
        congrArg (fun x => x - B (u 0) (v 0) - R) hsum.symm
