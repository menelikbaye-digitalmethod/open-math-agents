import OMAStatements.S_oeis_a126568
import Mathlib

open OMA.S_oeis_a126568 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a126568.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 6*X + 5*X^2 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (48 + 48*X - 1956*X^2 + 2760*X^3 - 900*X^4)*(X*d⁄dX ℚ G) + (-120*X - 708*X^2 + 1320*X^3 - 900*X^4)*G = -24*X - 180*X^2 := mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg (coeff 0) h : (1 - 5*X : ℚ⟦X⟧) ≠ 0) (by
    linear_combination (2*X + 15*X^2)*((6 - 36*X + 30*X^2)*h2 - (-18 + 30*X)*hG + (3)^2*(S*h1 - 2*d⁄dX ℚ S*hS)))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+4)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/12
