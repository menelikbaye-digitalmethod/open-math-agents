import OMAStatements.S_oeis_a025255
import Mathlib

open PowerSeries Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a025255.main := by
  rintro a b c d h (_|_|_|_|_|_|m) _
  repeat omega
  let B := mk (a <| · + 1)
  have H : ∀ n, a (n + 4) = ∑ x ∈ range (n + 1), a (x + 1) * a (n + 2 - x + 1) := fun n => by
    rw [h _ le_add_self]
    apply sum_nbij' (· - 1) (· + 1) <;> grind
  have w : X * (X * (B * B)) = X * (B + X * (B + X * (B + B + B))) - (X + X * (X + X + X + X * X)) := by
    ext n
    match n with
    | 0 | 1 | 2 | 3 | n + 4 => simp [B, H, b, c, d, coeff_mul _ B B, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X] <;> ring
  have g := congrArg (d⁄dX ℚ) w
  simp at g
  set D := d⁄dX ℚ B
  have E := congrArg (coeff (m + 5)) (by linear_combination (2 * X * B - 1 - X - 3 * X ^ 2) * g - (4 * B + 4 * X * D - 2 - 12 * X) * w : B + X * (D + X * (X * (X * (2 • D + X * (9 • D) - 9 • B) - B - 5 • D) - 2 • D) - B) = 1 + 5 • X - 6 • X ^ 2 - 17 • X ^ 3 - 3 • X ^ 4)
  simp [B, D, coeff_derivative, coeff_X, coeff_X_pow, -nsmul_eq_mul] at E ⊢
  linear_combination E
