import OMAStatements.S_mo_70174
import Mathlib
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_70174.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ μ ν ρ _ _ _ S T hm hS hT eS eT hr ha hb
  have hx : ρ.map Prod.fst = μ := by
    apply ext_of_generate_finite S eS hS
    · intro s hs
      have h : MeasurableSet s := eS.symm ▸ MeasurableSpace.measurableSet_generateFrom hs
      rw [Measure.map_apply measurable_fst h]
      exact ha s hs
    · rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
      exact hr
  have hy : ρ.map Prod.snd = ν := by
    apply ext_of_generate_finite T eT hT
    · intro s hs
      have h : MeasurableSet s := eT.symm ▸ MeasurableSpace.measurableSet_generateFrom hs
      rw [Measure.map_apply measurable_snd h]
      exact hb s hs
    · rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ]
      exact hr.trans hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [← hx, Measure.map_apply measurable_fst hs]
  · intro s hs
    rw [← hy, Measure.map_apply measurable_snd hs]
  · intro f
    rw [← hx, integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  · intro g
    rw [← hy, integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable]
