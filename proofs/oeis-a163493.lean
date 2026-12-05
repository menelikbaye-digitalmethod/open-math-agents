import OMAStatements.S_oeis_a163493
import Mathlib

open OMA.S_oeis_a163493 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a163493.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 2*X + X^2 - 4*X^3 + 4*X^4 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (-4 + 4*X + 12*X^2 - 4*X^3 + 8*X^4 - 48*X^5 + 32*X^6)*(X*d⁄dX ℚ G) + (12*X - 24*X^2 + 36*X^3 - 40*X^4 - 16*X^5 + 32*X^6)*G = 4*X - 8*X^2 + 16*X^3 := mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg (coeff 0) h : (1 - X - 4*X^3 : ℚ⟦X⟧) ≠ 0) (by
    linear_combination -X*((2 - 6*X^2 - 4*X^3 - 8*X^4 + 16*X^5)*h2 - (2 - 10*X - 4*X^2 - 24*X^3 + 48*X^4)*hG + (1 + 2*X)^2*(S*h1 - 2*d⁄dX ℚ S*hS)))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+6)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/4
