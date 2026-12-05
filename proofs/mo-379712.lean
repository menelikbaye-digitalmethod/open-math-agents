import OMAStatements.S_mo_379712
import Mathlib

/-!
Proof of mo-379712. `f = α P + (z - X) P'` has leading coefficient `α - 3 ≠ 0` in degree 3, so
Mathlib's `Polynomial.discr_of_degree_eq_three` expresses its discriminant through its four
coefficients; the claimed formula is then a polynomial identity checked by `ring`.
-/

open OMA.S_mo_379712 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_379712.main := by
  intro b c k α z hα
  have hf : f b c k α z = C (α - 3) * X ^ 3 + C (α * b + z * 3 - 2 * b) * X ^ 2 +
      C (α * c + z * 2 * b - c) * X + C (α * k + z * c) := by
    unfold f P
    simp only [derivative_add, derivative_X_pow, derivative_C_mul_X_pow, derivative_C_mul_X,
      derivative_C, derivative_mul, derivative_X, map_sub, map_add, map_mul, C_ofNat]
    simp only [Nat.cast_ofNat, map_natCast, map_ofNat, C_ofNat, Nat.cast_one]
    ring
  have hdeg : (f b c k α z).degree = 3 := by
    rw [hf]
    have h3 : α - 3 ≠ 0 := sub_ne_zero.2 hα
    compute_degree!
  rw [discr_of_degree_eq_three hdeg, hf]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_C_mul_X_pow,
    coeff_C_mul_X]
  norm_num
  unfold R
  ring
