import OMAStatements.S_mo_345726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345726.main := by
  let u : ℝ := (1 + Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5gt1 : 1 < Real.sqrt 5 := by
    have h1 : Real.sqrt 1 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using h1
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_inv : u⁻¹ = (Real.sqrt 5 - 1) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    dsimp only [u]
    nlinarith [hsq5]
  refine ⟨u, ⟨1 / 2, 1 / 2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [u]; push_cast; ring
  · refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, ?_, ?_⟩
    · refine Polynomial.Monic.sub_of_left ?_ ?_
      · refine Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2) ?_
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        decide
      · rw [Polynomial.degree_one]
        have hdeg : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).degree = 2 := by
          rw [Polynomial.degree_sub_eq_left_of_degree_lt]
          · exact Polynomial.degree_X_pow 2
          · rw [Polynomial.degree_X, Polynomial.degree_X_pow]; decide
        rw [hdeg]; decide
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one]
      dsimp only [u]
      nlinarith [hsq5]
  · refine ⟨Polynomial.X ^ 2 + Polynomial.X - 1, ?_, ?_⟩
    · refine Polynomial.Monic.sub_of_left ?_ ?_
      · refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) ?_
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        decide
      · rw [Polynomial.degree_one]
        have hdeg : (Polynomial.X ^ 2 + Polynomial.X : Polynomial ℤ).degree = 2 := by
          rw [Polynomial.degree_add_eq_left_of_degree_lt]
          · exact Polynomial.degree_X_pow 2
          · rw [Polynomial.degree_X, Polynomial.degree_X_pow]; decide
        rw [hdeg]; decide
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_one]
      rw [hu_inv]
      nlinarith [hsq5]
  · dsimp only [u]; linarith
  · dsimp only [u]; linarith
