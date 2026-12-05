import OMAStatements.S_oeis_a052736

-- Compare coefficients of X: the root has coeff 1 equal to -3, so the identity reads 2 = 0.
open OMA.S_oeis_a052736 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a052736.main) := fun ⟨r, a, h, e⟩ => by
  apply_fun coeff 1 at h e
  simp [sq, coeff_mul, Finset.Nat.antidiagonal_succ, royalSeries, largeSchroeder, a] at *
  linarith
