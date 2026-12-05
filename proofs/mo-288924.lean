import OMAStatements.S_mo_288924
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288924.main := by
  constructor
  · intro α _ n m hn x
    dsimp
    have hmass :
        ((n : ENNReal)⁻¹ • (∑ i : Fin m, MeasureTheory.Measure.dirac (x i))) Set.univ =
          (m : ENNReal) / n := by
      simp [MeasureTheory.Measure.smul_apply, div_eq_mul_inv, mul_comm]
    refine ⟨hmass, ?_⟩
    intro hnm hprob
    rw [MeasureTheory.isProbabilityMeasure_iff, hmass] at hprob
    have hh := congrArg ENNReal.toReal hprob
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hnmR : (n : ℝ) < m := by exact_mod_cast hnm
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one] at hh
    have := (div_eq_one_iff_eq (ne_of_gt hnR)).mp hh
    linarith
  · intro α _ _ μ ν _ _ r hw hr hne hp
    have hc := hw (BoundedContinuousFunction.const α (1 : ℝ))
    have hν : ν.real Set.univ = 1 := by
      rw [MeasureTheory.measureReal_def, (MeasureTheory.isProbabilityMeasure_iff.mp hp)]
      simp
    have hc' : Filter.Tendsto (fun k => (μ k).real Set.univ) Filter.atTop (nhds (1 : ℝ)) := by
      simpa [MeasureTheory.integral_const, hν] using hc
    exact hne (tendsto_nhds_unique hr hc')
