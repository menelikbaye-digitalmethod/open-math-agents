import OMAStatements.S_oeis_a132900
import Mathlib

open PowerSeries OMA.S_oeis_a132900 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a132900.main := by
  rintro (_|_|_|m) h
  iterate 3 simp_all [a, motzkin]
  set A := mk fun n => (motzkin n : ℤ)
  have e : 1 + X * (A + X * (A * A)) = A := by
    ext (_|_|n) <;> simp [A, motzkin]
    simp [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
  have e1 := congrArg (d⁄dX ℤ) e
  simp at e1
  set B := d⁄dX ℤ A
  have h : X * (X * B + 2 • A) = 2 • (X * (X * (X * B) + 1)) + 3 • (X * (X * (X * (X * B + A) + A))) := by
    linear_combination X ^ 2 * (2 * X ^ 2 * A + X - 1) * e1 - 2 * X * (2 * X ^ 3 * B + 2 * X ^ 2 * A + 1) * e
  apply_fun coeff (m + 4) at h
  simp [-nsmul_eq_mul, A, B, coeff_derivative, a] at h ⊢
  linear_combination 3 ^ (m + 3) * h
