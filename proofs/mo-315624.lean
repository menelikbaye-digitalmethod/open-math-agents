import OMAStatements.S_mo_315624
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315624.main := by
  intro μ ν _ _ h
  exact MeasureTheory.Measure.withDensity_rnDeriv_eq μ ν h
