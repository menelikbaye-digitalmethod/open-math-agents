import OMAStatements.S_oeis_a025269
import Mathlib

open PowerSeries Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a025269.main := by
  rintro a _ _ _ _ _ (_|_|_|_|_|m) _ <;> try lia
  let A := mk a - C (a 0)
  have e n : range (n + 6) = insert 0 (insert (n + 5) (Icc 1 (n + 4))) := by grind
  have W : A * A = A - (2 • X - 3 • X ^ 2 - 3 • X ^ 3 - 4 • X ^ 4) := by
    ext (_|_|_|_|_|n) <;> simp [A, sub_mul, mul_sub, coeff_mul _ (mk a) (mk a), Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X, -nsmul_eq_mul, *] <;> ring
  have H := congrArg (d⁄dX ℚ) W
  simp [-nsmul_eq_mul] at H
  set D := d⁄dX ℚ A
  have E : X * (X * (X * (X * 16 • D + 12 • D - 32 • A) + 12 • D - 18 • A) - 8 • D - 12 • A) + D + 4 • A = 1 + 1 - 6 • X - 9 • X ^ 2 - 16 • X ^ 3 := by
    linear_combination (2 * A - 1) * H - 4 * D * W
  apply_fun coeff (m + 4) at E
  simp [D, A, coeff_derivative, coeff_X, -nsmul_eq_mul] at E
  grind
