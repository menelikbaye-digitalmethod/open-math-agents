import OMAStatements.S_oeis_a187256
import Mathlib

open PowerSeries OMA.S_oeis_a187256
abbrev F : ℤ⟦X⟧ := mk a
theorem OMA.solution : type_of% @OMA.S_oeis_a187256.main := by
  intro n hn
  rw [← Nat.sub_add_cancel hn]
  have hW : F = 1 + X * (F + F + X * (F * F - F)) := by
    ext (_|_|n) <;> simp [a, coeff_mul _ F, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
    ring
  have h := congr(d⁄dX ℤ $hW)
  simp at h
  let U := d⁄dX ℤ (X * F)
  have E := congr(coeff (n - 4 + 5) $(show X * (X * (4 • U + 2 • F + X * (X * (4 • U - 2 • F + X * (F - U)) - 2 • U)) - F - U) = 2 • X ^ 3 - 2 • X by
    simp [U]
    linear_combination (-X^2+2*X^3-X^4+2*X^4*F) * h + (-2*X+2*X^3-4*X^4*d⁄dX ℤ F-4*X^3*F) * hW))
  simp [U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
  linarith
