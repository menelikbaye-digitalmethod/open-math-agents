import OMAStatements.S_oeis_a126931
import Mathlib

open PowerSeries OMA.S_oeis_a126931
abbrev F : ℤ⟦X⟧ := mk a
theorem OMA.solution : type_of% @OMA.S_oeis_a126931.main := by
  intro n hn
  rw [← Nat.sub_add_cancel hn]
  have hW : F = 1 + X * (6 • F - 3 • (F * F) + X * (10 • (F * F))) := by
    ext (_|_|n) <;> simp [a, coeff_mul _ F, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range, -nsmul_eq_mul]
  have h := congr(d⁄dX ℤ $hW)
  simp [-nsmul_eq_mul] at h
  let U := d⁄dX ℤ (X * F)
  have E := congr(coeff (n - 3 + 4) $(show X * (3 • U + X * (X * (12 • F - 12 • U + X * (40 • U)) - 10 • F - 10 • U)) = 3 • X - 2 • X ^ 2 by
    simp [U]
    linear_combination (3*X^2-28*X^3+60*X^4+(18*X^3-120*X^4+200*X^5)*F) * h + (3*X-2*X^2+(-36*X^3+240*X^4-400*X^5)*d⁄dX ℤ F+(-18*X^2+180*X^3-400*X^4)*F) * hW))
  simp [U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
  linarith
