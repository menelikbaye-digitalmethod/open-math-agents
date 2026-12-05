import OMAStatements.S_oeis_a025248
import Mathlib

open PowerSeries Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a025248.main := by
  rintro a _ _ _ _ (_|_|_|_|_|m) _ <;> try lia
  let A := mk a - C (a 0)
  have e n : range (n + 5) = insert 0 (insert (n + 2) (insert (n + 3) (insert (n + 4) (Icc 1 (n + 1))))) := by grind
  have W : A * A = A + X * A - (X + 2 • X ^ 3) := by
    ext (_|_|_|_|n) <;> simp [A, sub_mul, mul_sub, coeff_mul _ (mk a) (mk a), Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X, -nsmul_eq_mul, *] <;> ring
  have H := congrArg (d⁄dX ℚ) W
  simp [-nsmul_eq_mul] at H
  set D := d⁄dX ℚ A
  have E : X * (X * (D + 12 • A - X * 8 • D) - 2 • D - A) + D + A = 1 - X + 6 • X ^ 2 + 2 • X ^ 3 := by
    linear_combination (2 * A - 1 - X) * H - (4 * D - 2) * W
  apply_fun coeff (m + 4) at E
  simp [D, A, coeff_derivative, coeff_X, -nsmul_eq_mul] at E
  grind
