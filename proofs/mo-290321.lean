import OMAStatements.S_mo_290321
import Mathlib
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_290321.main := by
  intro n Q _ _ _ P μ hμ hac e loc _ dos hdos
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hnull
  have hz (u : OMA.S_mo_290321.H n) : ENNReal.ofReal (‖P B u‖ ^ 2) = 0 := by
    rw [← hμ u B hB]
    exact hac u hnull
  rw [hdos B hB]
  simp [hz]
