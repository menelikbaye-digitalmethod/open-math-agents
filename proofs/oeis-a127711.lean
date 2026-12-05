import OMAStatements.S_oeis_a127711
import Mathlib

open OMA.S_oeis_a127711

-- triangle = diag(catalan)⁻¹ * U with U a unit lower-triangular integer matrix, so its inverse is U⁻¹ * diag(catalan).
theorem OMA.solution : type_of% @OMA.S_oeis_a127711.main := fun N i j => by
  let U := Matrix.of fun r c : Fin (N + 1) => if c.1 ≤ r ∧ r.1 ≤ 2 * c then (1 : ℤ) else 0
  have h : IsUnit U.det := by
    rw [U.det_of_isLowerTriangular fun r c h => if_neg (by simp_all)]
    simp [U, two_mul]
  have c (k : ℕ) : Nat.fib (k + 1) ≠ 0 := (Nat.fib_pos.2 (Nat.succ_pos k)).ne'
  use U⁻¹ i j * Nat.fib (j.1 + 1)
  rw [Matrix.inv_eq_left_inv (B := (algebraMap ℤ ℚ).mapMatrix U⁻¹ * .diagonal (fun k => (Nat.fib (k.1 + 1) : ℚ)))]
  · simp [Matrix.mul_diagonal]
  rw [mul_assoc, show Matrix.diagonal _ * triangle N = (algebraMap ℤ ℚ).mapMatrix U by
    ext
    simp [triangle, U, c], ← map_mul, U.nonsing_inv_mul h, map_one]
