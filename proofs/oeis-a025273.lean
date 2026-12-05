import OMAStatements.S_oeis_a025273
import Mathlib

open PowerSeries Finset Derivation
theorem OMA.solution : type_of% @OMA.S_oeis_a025273.main := by
  rintro a b c d e h (_|_|_|_|_|m) _
  repeat omega
  let B := mk (a <| · + 1)
  have H : ∀ n, a (n + 5) = ∑ x ∈ range (n + 4), a (x + 1) * a (n + 3 - x + 1) := fun n => by
    rw [h _ le_add_self]
    apply sum_nbij' (· - 1) (· + 1) <;> grind
  have w : X * (B * B) = B - (1 - X * (1 - X * (1 - X))) := by
    ext n
    match n with
    | 0 | 1 | 2 | 3 | n + 4 => simp [B, H, b, c, d, e, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X]
  have g := congrArg (d⁄dX ℚ) w
  simp at g
  set D := d⁄dX ℚ B
  have E := congrArg (coeff (m + 4)) (by simp; linear_combination (-2 * X * B - 1 - 4 * X ^ 2 * D) * w + X * (2 * X * B - 1) * g : B + X * (D - 2 • B + X * (X * (4 • D + 2 • B + X * (4 • (d⁄dX ℚ (X * B) - B) - 4 • D - 4 • B)) - 4 • D)) = 1 - 2 • X + 3 • X ^ 2 - 4 • X ^ 3)
  simp [B, D, coeff_derivative, coeff_X, coeff_X_pow, -nsmul_eq_mul, -leibniz] at E ⊢
  linear_combination E
