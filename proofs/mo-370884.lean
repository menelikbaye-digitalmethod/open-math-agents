import OMAStatements.S_mo_370884
import Mathlib

open OMA.S_mo_370884 MeasureTheory Set Manifold
open scoped ContDiff ENNReal

private theorem direction {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace E M] [MeasurableSpace M] [BorelSpace M] {μ ν : Measure M} (hm : SmoothVolume μ) (hn : SmoothVolume ν) : μ ≪ ν := by
  classical
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  let U := fun x : M => (chartAt E x).source
  have hU (x : M) : IsOpen (U x) := (chartAt E x).open_source
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU (by intro x _; exact mem_iUnion.mpr ⟨x, mem_chart_source E x⟩)
  have loc (x : M) : μ (s ∩ U x) = 0 := by
    let c := chartAt E x
    obtain ⟨f, _, _, hf⟩ := hm x
    obtain ⟨g, hg, hgpos, hgval⟩ := hn x
    have hmeas := hs.inter (hU x).measurableSet
    rw [hf _ hmeas inter_subset_right]
    have zero := measure_mono_null (inter_subset_left : s ∩ U x ⊆ s) hz
    rw [hgval _ hmeas inter_subset_right] at zero
    have ha : AEMeasurable (fun y => ENNReal.ofReal (g y)) (volume.restrict c.target) := (hg.continuousOn.aemeasurable c.open_target.measurableSet).ennreal_ofReal
    have hp : ∀ᵐ y ∂(volume.restrict c.target), ENNReal.ofReal (g y) ≠ 0 := (ae_restrict_mem c.open_target.measurableSet).mono (fun y hy => (ENNReal.ofReal_pos.mpr (hgpos y hy)).ne')
    exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous' ha hp) zero
  apply measure_mono_null (t := ⋃ x ∈ (↑t : Set M), s ∩ U x)
  · intro y hy
    obtain ⟨x, hx⟩ := mem_iUnion.mp (ht (mem_univ y))
    obtain ⟨hxt, hyx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxt, hy, hyx⟩⟩
  · exact (measure_biUnion_null_iff t.countable_toSet).2 (fun x _ => loc x)

theorem OMA.solution : type_of% @OMA.S_mo_370884.main := by
  intro M _ _ _ _ _ _ _ _ _ μ ν hm hn
  exact ⟨direction hm hn, direction hn hm⟩
