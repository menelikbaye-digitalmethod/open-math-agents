import OMAStatements.S_oeis_a055838

open PowerSeries OMA.S_oeis_a055838
namespace OMA

noncomputable def Q : ℚ⟦X⟧ := 1 - X - X ^ 2
noncomputable def U : ℚ⟦X⟧ := Q⁻¹
noncomputable def col (k : ℕ) : ℚ⟦X⟧ := mk fun i => (T i k : ℚ)

theorem qu : Q * U = 1 := PowerSeries.mul_inv_cancel _ (by simp [Q])

theorem c0 : Q * col 0 = 1 := by
  ext (_|_|i) <;> simp [Q, col, sub_mul, coeff_X_pow_mul', T]

theorem cs (k : ℕ) : Q * col (k+1) = X * (col k - C (T 0 k : ℚ)) := by
  ext (_|_|i) <;> simp [Q, col, sub_mul, coeff_X_pow_mul', T] <;> split_ifs <;> simp <;> ring

theorem cc (k : ℕ) : col k = C (T 0 k : ℚ) + (1 + X) * U ^ (k + 1) * X ^ (k + 1) := by
  induction k with
  | zero => simp [T]; linear_combination U * c0 + (1 - col 0) * qu - U * Q.eq_1
  | succ k ih => simp [T]; linear_combination U * cs k + X * U * ih - col (k+1) * qu

theorem diag (n : ℕ) : (a n : ℚ) = coeff (n + 3) ((1 + X) * U ^ (n + 1)) := by
  rw [a, show 2 * n + 4 = n + 3 + (n + 1) by ring]
  simpa [col, coeff_C, -map_natCast] using congrArg (coeff (n + 3 + (n + 1))) (cc n)

theorem qp (n k : ℕ) : U ^ n = Q ^ k * U ^ (n + k) := by
  rw [pow_add, mul_left_comm, ← mul_pow, qu, one_pow, mul_one]

theorem dp (m : ℕ) : d⁄dX ℚ (U ^ (m + 2)) = -(m + 2) * U ^ (m + 3) * d⁄dX ℚ Q := by
  simp [U]
  ring

noncomputable def S (n : ℚ) : ℚ⟦X⟧ :=
  C (5*n - 5*n^2) + C (7*n^2 + 9*n - 16) * X +
    C (26*n^2 + 6*n - 26) * X^2 + C (2*n^2 + 3*n + 1) * X^3 +
    C (12 - 9*n - 21*n^2) * X^4 + C (3 - 6*n - 9*n^2) * X^5

theorem E (m : ℕ) : X * d⁄dX ℚ (S (m+2) * U^(m+2)) - (m + 5 : ℚ) • (S (m+2) * U^(m+2)) =
    (5*(m+2)*(m+5)*(m+1) : ℚ) • ((1+X) * U^(m+3)) + (-2*(m+1)*(11*m+30)*(m+4) : ℚ) • (X * ((1+X) * U^(m+2))) + (-3*(3*m+5)*(3*m+4)*(m+3) : ℚ) • (X * (X * ((1+X)*U^(m+1)))) := by
  rw [Derivation.leibniz, dp, qp (m+1) 2, qp (m+2) 1]
  simp only [S, Q, map_add, map_sub, Derivation.leibniz, derivative_C, derivative_X, derivative_pow, derivative_one]
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, map_neg, smul_eq_C_mul]
  ring

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a055838.main := by
  rintro (_|_|m) h <;> try omega
  have := congrArg (coeff (m+5)) (E m)
  simp [coeff_derivative, ← diag, -Derivation.leibniz] at this
  qify
  push_cast at *
  simp
  linear_combination -this
