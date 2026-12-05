import OMAStatements.S_mo_90460

-- Problem: mo-90460 (statement written in this run, statements/mo-90460.lean)
-- Credit: @julianibarz

open MeasureTheory OMA.S_mo_90460

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90460.main) := by
  rintro ⟨X, m, ⟨x⟩, h⟩
  let _ : MeasurableSpace X := m
  let δ : SignedMeasure X := (Measure.dirac x).toSignedMeasure
  let t : O X := SymmetricAlgebra.ι ℝ (SignedMeasure X) δ
  have hδ : δ Set.univ = 1 := by
    dsimp only [δ]
    rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def]
    simp
  have lift_at_t (f : SignedMeasure X →ₗ[ℝ] ℝ) :
      (SymmetricAlgebra.lift f).toRingHom t = f δ :=
    SymmetricAlgebra.lift_ι_apply f δ
  have eval_zero_or_one (U : {U : Set X // MeasurableSet U}) :
      e X U t = 0 ∨ e X U t = 1 := by
    have eval_at_t : e X U t = δ U.1 := lift_at_t (evalLin X U.1)
    rw [eval_at_t]
    dsimp only [δ]
    rw [Measure.toSignedMeasure_apply_measurable U.2, measureReal_def]
    rcases Measure.dirac_apply_eq_zero_or_one (a := x) (s := U.1) with hU | hU <;> simp [hU]
  let φ : O X →+* ℝ := (SymmetricAlgebra.lift ((2 : ℝ) • evalLin X Set.univ)).toRingHom
  have hφ : φ t = 2 := by
    dsimp only [φ]
    rw [lift_at_t]
    change (2 : ℝ) * δ Set.univ = 2
    rw [hδ, mul_one]
  rcases h with hSurj | hSep
  · obtain ⟨U, hU⟩ := hSurj φ
    have hval : e X U t = 2 := hU ▸ hφ
    rcases eval_zero_or_one U with h0 | h1 <;> linarith
  · have hp : t ^ 2 - t = 0 := by
      apply hSep
      intro U
      rw [map_sub, map_pow, map_zero]
      rcases eval_zero_or_one U with h0 | h1
      · rw [h0]
        norm_num
      · rw [h1]
        norm_num
    have hpφ := congrArg (fun p : O X => φ p) hp
    change φ (t ^ 2 - t) = φ 0 at hpφ
    rw [map_sub, map_pow, map_zero, hφ] at hpφ
    norm_num at hpφ
