import OMAStatements.S_mo_257963

open MeasureTheory OMA.S_mo_257963
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_257963.main := by
  intro d N m μ _ Y harea horth hrot x r
  let A := μ.real Set.univ
  let s (q : UnitSphere d) := ∑ i, (Y i q) ^ 2
  have hc (y : UnitSphere d) : s y = s x := by
    obtain ⟨U, hU, hxy⟩ := hrot x y
    let v : Fin N → ℝ := fun i => Y i x
    have hdot : dotProduct (U *ᵥ v) (U *ᵥ v) = dotProduct v v := by
      calc
        _ = dotProduct v (Uᵀ *ᵥ (U *ᵥ v)) :=
          (Matrix.dotProduct_transpose_mulVec U v (U *ᵥ v)).symm
        _ = _ := by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    change U *ᵥ v = fun i => Y i y at hxy
    rw [hxy] at hdot
    simpa [dotProduct, s, v, pow_two] using hdot
  have hInt : A * s x = (N : ℝ) := by
    calc
      _ = ∫ _ : UnitSphere d, s x ∂μ := by simp [A, MeasureTheory.integral_const, smul_eq_mul]
      _ = ∫ y, s y ∂μ := by simp_rw [hc]
      _ = ∑ i : Fin N, ∫ y, (Y i y) ^ 2 ∂μ := by
        dsimp only [s]
        rw [MeasureTheory.integral_finsetSum]
        intro i _
        simpa [pow_two] using (horth i i).1
      _ = (N : ℝ) := by
        have hnorm (i : Fin N) : (∫ y, (Y i y) ^ 2 ∂μ) = 1 := by
          simpa [pow_two] using (horth i i).2
        simp [hnorm]
  have hs : s x = (N : ℝ) / A := by
    apply (eq_div_iff (ne_of_gt harea)).mpr
    simpa [mul_comm] using hInt
  have hscaled (c : ℝ) : ∑ i, (c * Y i x) ^ 2 = c ^ 2 * s x := by
    simp only [mul_pow, s, Finset.mul_sum]
  have hr : (r ^ m) ^ 2 = r ^ (2 * m) := by rw [← pow_mul, Nat.mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hscaled, hs, hr]
    ring
  · change (∑ i, (r ^ m * Real.sqrt A * Y i x) ^ 2) = r ^ (2 * m) * N
    rw [hscaled, hs, mul_pow, hr, Real.sq_sqrt (show 0 ≤ A from harea.le)]
    field_simp [show A ≠ 0 from ne_of_gt harea]
  · change (∑ i, (r ^ m * A * Y i x) ^ 2) = r ^ (2 * m) * N * A
    rw [hscaled, hs, mul_pow, hr]
    field_simp [show A ≠ 0 from ne_of_gt harea]
  · change s x = (N : ℝ) * A ↔ N = 0 ∨ A = 1
    rw [hs]
    by_cases hN : N = 0
    · simp [hN]
    · have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      simp only [hN, false_or]
      constructor
      · intro h
        have hmul := (div_eq_iff (ne_of_gt harea)).mp h
        have he : (N : ℝ) * 1 = (N : ℝ) * A ^ 2 := by
          calc
            _ = (N : ℝ) := mul_one _
            _ = (N : ℝ) * A * A := hmul
            _ = _ := by ring
        have ha := mul_left_cancel₀ hNz he
        nlinarith
      · intro h
        simp [h]
