import OMAStatements.S_oeis_a225887
import Mathlib

open PowerSeries OMA.S_oeis_a225887
abbrev F : ℤ⟦X⟧ := mk a
theorem OMA.solution : type_of% @OMA.S_oeis_a225887.main := by
  intro n hn
  rw [← Nat.sub_add_cancel hn]
  have hW : F = 1 + X * (5 • F - F * F + X * (6 • (F * F))) := by
    ext (_|_|n) <;> simp [a, coeff_mul _ F, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range, -nsmul_eq_mul]
  have h := congr(d⁄dX ℤ $hW)
  simp [-nsmul_eq_mul] at h
  let U := d⁄dX ℤ (X * F)
  have E := congr(coeff (n - 3 + 4) $(show X * (X * (12 • U + 3 • F + X * (X * (6 • U) - 17 • F - 37 • U)) - U) = 7 • X ^ 2 - X by
    simp [U]
    linear_combination (-X^2+11*X^3-30*X^4+(-2*X^3+24*X^4-72*X^5)*F) * h + (-X+7*X^2+(4*X^3-48*X^4+144*X^5)*d⁄dX ℤ F+(2*X^2-36*X^3+144*X^4)*F) * hW))
  simp [U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
  linarith
