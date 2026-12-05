import OMAStatements.S_mo_93283

open OMA.S_mo_93283
open MeasureTheory ProbabilityTheory
theorem OMA.solution : type_of% @OMA.S_mo_93283.main := by
  letI : IsProbabilityMeasure G := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  have hm : hit (-1) = ∅ := by
    ext ⟨u,v⟩
    by_cases h : 0 < u <;> simp [hit, clock, value, switch, h] <;> grind
  have hp : hit 1 = Set.Iio (0:ℝ) ×ˢ Set.univ := by
    ext ⟨u,v⟩
    by_cases h : 0 < u <;> simp [hit, clock, value, switch, h] <;> grind
  rw [hm, hp, Measure.prod_prod]
  simp only [measure_empty, measure_univ, mul_one, true_and]
  by_contra! h
  have hz : G (Set.Iio 0) = 0 := nonpos_iff_eq_zero.mp h
  have hv := (gaussianReal_absolutelyContinuous' 0 (show (1:NNReal) ≠ 0 by norm_num)) hz
  simpa using hv
