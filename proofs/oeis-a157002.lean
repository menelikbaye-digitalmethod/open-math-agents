import OMAStatements.S_oeis_a157002
import Mathlib

open PowerSeries OMA.S_oeis_a157002
abbrev F : ℤ⟦X⟧ := mk a
theorem OMA.solution : type_of% @OMA.S_oeis_a157002.main := by
  intro n hn
  rw [← Nat.sub_add_cancel hn]
  have hW : F = 1 + X * (F * F - 1 + X * (F * F)) := by
    ext (_|_|n) <;> simp [a, coeff_mul _ F, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  have h := congr(d⁄dX ℤ $hW)
  simp at h
  let U := d⁄dX ℤ (X * F)
  have E := congr(coeff (n - 4 + 5) $(show X * (X * (3 • U - 3 • F + X * (4 • U + 2 • F + X * (6 • F - 4 • U + X * (2 • F - 4 • U)))) - U) = 3 • X ^ 3 - X by
    simp [U]
    linear_combination (-X^2-X^3+(2*X^3+4*X^4+2*X^5)*F) * h + (-X-2*X^2-(4*X^3+8*X^4+4*X^5)*d⁄dX ℤ F-(2*X^2+6*X^3+4*X^4)*F) * hW))
  simp [U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
  linarith
