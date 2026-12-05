import OMAStatements.S_mo_150378

open MeasureTheory Set Polynomial OMA.S_mo_150378

theorem OMA.solution : type_of% @OMA.S_mo_150378.main := by
  intro α δ k n _ hδ P
  simp_rw [← eval_pow, ← eval_mul]
  let term (j : ℕ) (x : ℝ) := P.coeff j * (Real.exp (-x) * x ^ (α - δ + j))
  have hpos (j : ℕ) : 0 < α - δ + (j : ℝ) + 1 := by linarith [j.cast_nonneg (α := ℝ)]
  have expand : (∫ x : ℝ in Ioi 0, P.eval x * x ^ (α - δ) * Real.exp (-x)) =
      ∫ x : ℝ in Ioi 0, ∑ j ∈ Finset.range (P.natDegree + 1), term j x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    rw [Real.rpow_add hx, Real.rpow_natCast]
    ring
  rw [expand, integral_finsetSum]
  · simp_rw [term, integral_const_mul, Real.Gamma_eq_integral (hpos _), add_sub_cancel_right]
  · intro j _
    simpa [term] using (Real.GammaIntegral_convergent (hpos j)).const_mul (P.coeff j)
