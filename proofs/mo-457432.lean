import OMAStatements.S_mo_457432

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_457432.main := by
  intro X Y _ _ _ _ μ _
  have h := Measure.absolutelyContinuous_compProd_right_iff
    (μ := μ.fst) (κ := Kernel.const X μ.snd) (η := μ.condKernel)
  rw [Measure.compProd_const, μ.disintegrate μ.condKernel] at h
  simpa only [Kernel.const_apply] using h
