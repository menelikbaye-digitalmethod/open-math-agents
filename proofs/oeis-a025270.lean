import OMAStatements.S_oeis_a025270
import Mathlib

open PowerSeries Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a025270.main := by
  rintro a _ _ _ _ _ (_|_|_|_|_|m) _ <;> try lia
  let A := mk a - C (a 0)
  have e n : range (n + 6) = insert 0 (insert (n + 5) (Icc 1 (n + 4))) := by grind
  have W : A * A = A - (X + X ^ 2 - 3 • X ^ 3 - 5 • X ^ 4) := by
    ext (_|_|_|_|_|n) <;> simp [A, sub_mul, mul_sub, coeff_mul _ (mk a) (mk a), Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X, -nsmul_eq_mul, *] <;> ring
  have H := congrArg (d⁄dX ℚ) W
  simp [-nsmul_eq_mul] at H
  set D := d⁄dX ℚ A
  have E : X * (X * (X * (X * 20 • D + 12 • D - 40 • A) - 4 • D - 18 • A) + 4 • A - 4 • D) + D + 2 • A = 1 + 2 • X - 9 • X ^ 2 - 20 • X ^ 3 := by
    linear_combination (2 * A - 1) * H - 4 * D * W
  apply_fun coeff (m + 4) at E
  simp [D, A, coeff_derivative, coeff_X, -nsmul_eq_mul] at E
  grind
