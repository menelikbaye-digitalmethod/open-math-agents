import OMAStatements.S_oeis_a078113

-- Problem: A078113, Barker's g.f. as printed has the wrong sign: it gives a(1) = -2, but a(1) is a natural number.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The denominator (x-1)(2x^2-1) = 1 - x - 2x^2 + 2x^3 has constant coefficient 1, so the
coefficient of x^1 of the left side is a(1) (the coefficient of x^0 of the series is 0), while
on the right side it is -2. -/

open OMA.S_oeis_a078113 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078113.main) := by
  rintro ⟨-, -, hgf⟩
  have hnn : (0 : ℚ) ≤ (a 1 : ℚ) := Nat.cast_nonneg _
  generalize hf : (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = f at hgf
  have f0 : f 0 = 0 := by rw [← hf]; simp
  have f1 : f 1 = (a 1 : ℚ) := by rw [← hf]; simp
  have el : ∀ S : PowerSeries ℚ, S * ((X - 1) * (2 * X ^ 2 - 1)) =
      C (1 : ℚ) * (S * X ^ 0) + C (-1 : ℚ) * (S * X ^ 1) + C (-2 : ℚ) * (S * X ^ 2) +
        C (2 : ℚ) * (S * X ^ 3) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (X * (3 * X ^ 2 - 4 * X - 2) : PowerSeries ℚ) =
      (X ^ 1 : PowerSeries ℚ) * C (-2 : ℚ) + (X ^ 2 : PowerSeries ℚ) * C (-4 : ℚ) +
        (X ^ 3 : PowerSeries ℚ) * C (3 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hgf
  have h := congrArg (PowerSeries.coeff 1) hgf
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk] at h
  simp [f0, f1] at h
  linarith
