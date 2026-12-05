import OMAStatements.S_oeis_a346074
import Mathlib

open PowerSeries OMA.S_oeis_a346074
abbrev F : ℤ⟦X⟧ := mk a
theorem OMA.solution : type_of% @OMA.S_oeis_a346074.main := by
  intro n hn
  rw [← Nat.sub_add_cancel hn]
  have hW : F = mk 1 + X * (X * (X * (X * (X * (F * F))))) := by
    ext (_|_|_|_|_|n) <;> simp [a, coeff_mul _ F, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  have hV : (1 - X) * (F - X ^ 5 * F ^ 2) = 1 := by
    linear_combination (1 - X) * hW + mk_one_mul_one_sub_eq_one ℤ
  have h := congr(d⁄dX ℤ $hV)
  simp at h
  let U := d⁄dX ℤ (X * F)
  have E := congr(coeff (n - 6 + 7) $(show X * (4 • F + U + X * (X * (4 • F + U + X * (X * (X * (X * (8 • F + 4 • U) - 4 • U - 6 • F)))) - 2 • U - 8 • F)) = 5 • X - 4 • X ^ 2 by
    simp [U]
    linear_combination (X^2-X^3+(-2*X^7+2*X^8)*F) * h + (5*X-4*X^2+(4*X^7-4*X^8)*d⁄dX ℤ F+(10*X^6-12*X^7)*F) * hV))
  simp [U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
  linarith
