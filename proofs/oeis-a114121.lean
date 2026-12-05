import OMAStatements.S_oeis_a114121

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a114121.main := by
  intro S G hS _ hG n hn
  simp only [← map_ofNat C] at hS hG
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow] at h1 h2
  simp only [map_ofNat] at *
  have k : d⁄dX ℚ G * C 4 + d⁄dX ℚ G * X * C (-32) + d⁄dX ℚ G * X * X * C 64 + G * C (-8) + G * X * C 32 = C 8 * X := by
    simp only [map_ofNat, map_neg]
    linear_combination 2 * (1 - 4 * X) * h2 + 4 * hG + S * h1 - 2 * d⁄dX ℚ S * hS
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := congrArg (coeff (m + 1 + 1)) k
  simp [coeff_derivative] at this
  simp
  linear_combination this / 4
