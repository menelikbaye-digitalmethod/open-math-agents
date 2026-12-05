import OMAStatements.S_mo_280422

open OMA.S_mo_280422 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_280422.main := by
  intro n
  haveI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  haveI : IsProbabilityMeasure square := by unfold square; infer_instance
  apply lintegral_congr
  intro red
  have hc : Continuous (distance red) := by unfold distance; fun_prop
  have hn : Continuous (fun b : Fin (n+1) → Point => nearest red b) := by
    apply Continuous.finset_inf'_apply
    intro i _
    exact hc.comp (continuous_apply i)
  rw [lintegral_eq_lintegral_meas_lt _ (f := fun b : Fin (n+1) → Point => nearest red b)
    (Filter.Eventually.of_forall fun b => Finset.le_inf' _ _ fun i _ => Real.sqrt_nonneg _)
    hn.aemeasurable]
  apply lintegral_congr
  intro r
  have event : {b : Fin (n+1) → Point | r < nearest red b} =
      Set.univ.pi (fun _ => {y : Point | r < distance red y}) := by
    ext b
    simp [nearest, Set.mem_pi]
  rw [event, Measure.pi_pi]
  have hset : {y : Point | r < distance red y} = {y : Point | distance red y ≤ r}ᶜ := by
    ext y
    simp
  rw [hset, measure_compl (measurableSet_le hc.measurable measurable_const) (measure_ne_top _ _)]
  simp
