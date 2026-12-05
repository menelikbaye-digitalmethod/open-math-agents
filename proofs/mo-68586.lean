import OMAStatements.S_mo_68586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_68586.main := by
  intro I Baire Banach H metric X Y tx ty mx my h i
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  exact metric X Y h i
