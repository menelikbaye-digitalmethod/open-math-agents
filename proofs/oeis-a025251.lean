import OMAStatements.S_oeis_a025251

open PowerSeries Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a025251.main := by
  rintro a _ _ _ _ (_|_|_|_|_|_|_|m) _ <;> try lia
  let A := mk a - C (a 0)
  have e n : range (n + 5) = insert 0 (insert (n + 2) (insert (n + 3) (insert (n + 4) (Icc 1 (n + 1))))) := by grind
  have W : A * A = A + X * (X * A) - (X ^ 2 + 2 • X ^ 3) := by
    ext (_|_|_|_|n) <;> simp [A, sub_mul, mul_sub, coeff_mul _ (mk a) (mk a), Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X, -nsmul_eq_mul, *] <;> ring
  have H := congrArg (d⁄dX ℚ) W
  simp [-nsmul_eq_mul] at H
  set D := d⁄dX ℚ A
  have E : X * (X * (X * (X * D - 8 • D - 2 • A) + 12 • A - 2 • D) + 2 • A) + D = 2 • X + 6 • X ^ 2 - 2 • X ^ 3 - 2 • X ^ 4 := by grind
  have F := congrArg (coeff (m + 5)) E
  apply_fun coeff (m + 6) at E
  simp [D, A, coeff_derivative, coeff_X, -nsmul_eq_mul] at E F
  grind
