import OMAStatements.S_mo_324440

/-!
Proof of `mo-324440`: since `F x = 1` for all `x ≥ 1`, the Lebesgue integral of
`ENNReal.ofReal ((F x)^2)` over `[1, ∞)` equals `volume (Set.Ici 1) = ∞`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324440.main := by
  intro F hF
  have hcongr :
      ∫⁻ x in Set.Ici (1 : ℝ), ENNReal.ofReal (F x ^ 2) ∂MeasureTheory.volume =
        ∫⁻ _ in Set.Ici (1 : ℝ), (1 : ENNReal) ∂MeasureTheory.volume := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ici fun x hx => ?_
    simp [hF x hx]
  rw [hcongr, MeasureTheory.setLIntegral_const, one_mul, Real.volume_Ici]
