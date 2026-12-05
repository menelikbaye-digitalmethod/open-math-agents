import OMAStatements.S_mo_343476
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343476.main := by
  intro F f g hF hg hb hl
  exact MeasureTheory.tendsto_integral_of_dominated_convergence g hF hg hb hl
