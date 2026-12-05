import OMAStatements.S_mo_345362
import Mathlib

open MeasureTheory Measure in
theorem OMA.solution : type_of% @OMA.S_mo_345362.main := by
  intro d hd E
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
    ⟨by simp⟩
  letI : MeasurableSpace C(E, E) := borel C(E, E)
  haveI : BorelSpace C(E, E) := ⟨rfl⟩
  let c : ℝ → C(E, E) := fun x => ContinuousMap.const E (fun _ => x)
  have hc : Continuous c :=
    ContinuousMap.continuous_const'.comp (continuous_pi fun _ => continuous_id)
  have hcm : Measurable c := hc.measurable
  refine ⟨MeasureTheory.Measure.map c ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc 0 1)), ?_, ?_, ?_⟩
  · exact isProbabilityMeasure_map hcm.aemeasurable
  · refine ⟨fun f => ?_⟩
    rw [MeasureTheory.Measure.map_apply hcm (MeasurableSet.singleton f)]
    apply Set.Subsingleton.measure_zero
    intro x hx y hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
    have h := congrArg (fun F : C(E, E) => F 0 ⟨0, hd⟩) (hx.trans hy.symm)
    simpa [c] using h
  · intro g
    have hh : Continuous (fun f : C(E, E) => f.comp g) :=
      (ContinuousMap.compRightContinuousMap E g).continuous
    rw [MeasureTheory.Measure.map_map hh.measurable hcm]
    rfl
