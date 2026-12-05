import OMAStatements.S_mo_93248

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_93248.main) := by
  intro h
  classical
  have hmap : ∀ (n : Fin 7 → ℕ) (f : Fin 7 → ℝ) (s : Set ℝ), MeasurableSet s →
      (((100 : ENNReal)⁻¹ • ∑ j, (n j : ENNReal) • Measure.dirac j).map f) s =
        100⁻¹ * ∑ j, (n j : ENNReal) * s.indicator 1 (f j) := by
    intro n f s hs
    rw [Measure.map_apply (measurable_of_finite f) hs]
    simp [Set.indicator_apply]
  have hsing : ∀ (n : Fin 7 → ℕ) (i : Fin 7),
      ((100 : ENNReal)⁻¹ • ∑ j, (n j : ENNReal) • Measure.dirac j) {i} = 100⁻¹ * n i := by
    intro n i
    simp [Set.indicator_apply]
  have hprob : ∀ (n : Fin 7 → ℕ), ∑ j, n j = 100 →
      IsProbabilityMeasure ((100 : ENNReal)⁻¹ • ∑ j, (n j : ENNReal) • Measure.dirac j) := by
    intro n hn
    constructor
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← Nat.cast_sum, hn]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hcond : ∀ (n : Fin 7 → ℕ) (X Y : Fin 7 → ℝ), ∑ j, n j = 100 →
      (∀ A : Set ℝ, ∑ i, (n i : ℝ) * (X ⁻¹' A).indicator Y i = 0) →
      ((100 : ENNReal)⁻¹ • ∑ j, (n j : ENNReal) • Measure.dirac j)[Y |
          MeasurableSpace.comap X inferInstance] =ᵐ[(100 : ENNReal)⁻¹ •
          ∑ j, (n j : ENNReal) • Measure.dirac j] 0 := by
    intro n X Y hn hA
    have := hprob n hn
    refine (ae_eq_condExp_of_forall_setIntegral_eq (g := fun _ => (0 : ℝ))
      (measurable_of_finite X).comap_le
      Integrable.of_finite (fun s _ _ => integrableOn_zero) ?_
      stronglyMeasurable_const.aestronglyMeasurable).symm
    rintro s ⟨A, -, rfl⟩ -
    rw [integral_zero]
    rw [← integral_indicator (Set.toFinite _).measurableSet,
      integral_fintype Integrable.of_finite]
    simp only [measureReal_def, hsing, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    simp only [mul_assoc, ← Finset.mul_sum, hA, mul_zero]
  have hY1 : ∀ A : Set ℝ, ∑ i, ((![6, 3, 6, 37, 39, 6, 3] : Fin 7 → ℕ) i : ℝ) *
      ((![1, -1, 1, 0, -1, 1, -1] : Fin 7 → ℝ) ⁻¹' A).indicator
        (![1, 1, 0, 0, 0, -1, -1] : Fin 7 → ℝ) i = 0 := by
    intro A
    by_cases h1 : (1 : ℝ) ∈ A <;> by_cases h2 : (-1 : ℝ) ∈ A <;>
      simp [Fin.sum_univ_seven, Set.indicator_apply, h1, h2]
  have hY2 : ∀ A : Set ℝ, ∑ i, ((![3, 6, 33, 43, 6, 3, 6] : Fin 7 → ℕ) i : ℝ) *
      ((![-1, 0, -1, 0, 2, -1, 0] : Fin 7 → ℝ) ⁻¹' A).indicator
        (![1, 1, 0, 0, 0, -1, -1] : Fin 7 → ℝ) i = 0 := by
    intro A
    by_cases h1 : (0 : ℝ) ∈ A <;> by_cases h2 : (-1 : ℝ) ∈ A <;>
      simp [Fin.sum_univ_seven, Set.indicator_apply, h1, h2]
  have hn1 : ∑ j, (![6, 3, 6, 37, 39, 6, 3] : Fin 7 → ℕ) j = 100 := by
    simp [Fin.sum_univ_seven]
  have hn2 : ∑ j, (![3, 6, 33, 43, 6, 3, 6] : Fin 7 → ℕ) j = 100 := by
    simp [Fin.sum_univ_seven]
  have := hprob _ hn1
  have := hprob _ hn2
  have e := h (Fin 7) (Fin 7)
    ((100 : ENNReal)⁻¹ • ∑ j, ((![6, 3, 6, 37, 39, 6, 3] : Fin 7 → ℕ) j : ENNReal) •
      Measure.dirac j)
    ((100 : ENNReal)⁻¹ • ∑ j, ((![3, 6, 33, 43, 6, 3, 6] : Fin 7 → ℕ) j : ENNReal) •
      Measure.dirac j)
    ![1, -1, 1, 0, -1, 1, -1] ![1, 1, 0, 0, 0, -1, -1]
    ![-1, 0, -1, 0, 2, -1, 0] ![1, 1, 0, 0, 0, -1, -1]
    (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
    (measurable_of_finite _) Integrable.of_finite Integrable.of_finite
    (hcond _ _ _ hn1 hY1) (hcond _ _ _ hn2 hY2)
    (Measure.ext fun s hs => by
      rw [hmap _ _ s hs, hmap _ _ s hs]
      simp [Fin.sum_univ_seven]
      ring)
    (Measure.ext fun s hs => by
      rw [hmap _ _ s hs, hmap _ _ s hs]
      simp [Fin.sum_univ_seven]
      ring_nf)
  have e1 := congrArg (fun m : Measure ℝ => m {1}) e
  rw [hmap _ _ _ (measurableSet_singleton _), hmap _ _ _ (measurableSet_singleton _)] at e1
  simp [Fin.sum_univ_seven, Set.indicator_apply] at e1
  norm_num at e1
