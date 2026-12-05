import OMAStatements.S_mo_242461

open Set Filter MeasureTheory OMA.S_mo_242461
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_242461.main := by
  intro _ _ P _ ε hε _
  have hprob : ENNReal.ofReal (1-ε) < P univ := by
    rw [measure_univ, ENNReal.ofReal_lt_one]
    linarith
  obtain ⟨K, _, hK, hmass⟩ := MeasurableSet.exists_lt_isCompact_of_ne_top MeasurableSet.univ (measure_ne_top P _) hprob
  refine ⟨K, hK.isClosed.measurableSet, hmass, (hK.image (continuous_eval_const 0)).isBounded, ?_⟩
  intro N
  let : MetricSpace C(ℝ≥0,ℝ) := TopologicalSpace.metrizableSpaceMetric _
  have eval : Continuous (fun p : C(ℝ≥0,ℝ) × ℝ≥0 => p.1 p.2) := continuous_eval
  let : UniformSpace (C(ℝ≥0,ℝ) × ℝ≥0) := (inferInstance : PseudoMetricSpace (C(ℝ≥0,ℝ) × ℝ≥0)).toUniformSpace
  have unif := (hK.prod (isCompact_Icc (a := 0) (b := (N : ℝ≥0)))).uniformContinuousOn_of_continuous eval.continuousOn
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  by_cases htop : η = ⊤
  · simp [htop]
  have hreal : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
  obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuousOn_iff.mp unif η.toReal hreal
  filter_upwards [(eventually_lt_nhds hd).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with δ hδ
  refine iSup_le fun w => iSup_le fun hw => ?_
  unfold V
  refine iSup_le fun t => iSup_le fun s => iSup_le fun ⟨ht,hs,hds⟩ => ?_
  have near : dist (w,t) (w,s) < d := by
    simpa [Prod.dist_eq, NNReal.dist_eq] using hds.trans_lt hδ
  have dval := hdist (w,t) ⟨hw,bot_le,ht⟩ (w,s) ⟨hw,bot_le,hs⟩ near
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.dist_eq] using dval.le)
