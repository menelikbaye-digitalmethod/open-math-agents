import OMAStatements.S_oeis_a025268
import Mathlib

open PowerSeries Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a025268.main := by
  rintro a _ _ _ _ _ (_|_|_|_|_|_|m) _ <;> try lia
  let A := mk a - C (a 0)
  have e n : range (n + 6) = insert 0 (insert (n + 5) (Icc 1 (n + 4))) := by grind
  have W : A * A = A - (X - X ^ 3 - 2 • X ^ 4) := by
    ext (_|_|_|_|_|n) <;> simp [A, sub_mul, mul_sub, coeff_mul _ (mk a) (mk a), Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X, -nsmul_eq_mul, *] <;> ring
  have H := congrArg (d⁄dX ℚ) W
  simp [-nsmul_eq_mul] at H
  set D := d⁄dX ℚ A
  have E : X * (X * (X * (X * 8 • D + 4 • D - 16 • A) - 6 • A) - 4 • D) + D + 2 • A = 1 - 3 • X ^ 2 - 8 • X ^ 3 := by
    linear_combination (2 * A - 1) * H - 4 * D * W
  have F := congrArg (coeff (m + 4)) E
  apply_fun coeff (m + 5) at E
  simp [D, A, coeff_derivative, -nsmul_eq_mul] at E F
  grind
