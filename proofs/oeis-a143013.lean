import OMAStatements.S_oeis_a143013
import Mathlib

open PowerSeries OMA.S_oeis_a143013
abbrev F : ℤ⟦X⟧ := mk a
theorem OMA.solution : type_of% @OMA.S_oeis_a143013.main := by
  intro n hn
  rw [← Nat.sub_add_cancel hn]
  have hW : F = 1 + X * (1 + F + X * (F * F)) := by
    ext (_|_|n) <;> simp [a, coeff_mul _ F, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  have h := congr(d⁄dX ℤ $hW)
  simp at h
  let U := d⁄dX ℤ (X * F)
  have E := congr(coeff (n - 3 + 4) $(show X * (X * (2 • U + F + X * (3 • U + X * (4 • U - 2 • F))) - F - U) = X ^ 3 - 2 • X - 3 • X ^ 2 by
    simp [U]
    linear_combination (-X^2+X^3+2*X^4*F) * h + (-2*X-4*X^4*d⁄dX ℤ F-4*X^3*F) * hW))
  simp [U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
  linarith
