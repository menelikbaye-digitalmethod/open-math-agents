import OMAStatements.S_mo_251598

theorem OMA.solution : type_of% @OMA.S_mo_251598.main := by
  intro E₁ E₂ _ _ _ _ _ _ Ω mA P _ F _ X Y _ _ hX hXY hYF
  exact MeasureTheory.condExp_bilin_of_stronglyMeasurable_right
    (ContinuousLinearMap.id ℝ (E₁ →L[ℝ] E₂)) hYF hXY hX
