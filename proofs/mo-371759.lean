import OMAStatements.S_mo_371759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371759.main := by
  intro α _ μ _ X Xlim hX hXlim hconv
  apply MeasureTheory.tendstoInMeasure_of_tendsto_ae
  · intro n
    exact (hX n).aestronglyMeasurable
  · exact hconv
