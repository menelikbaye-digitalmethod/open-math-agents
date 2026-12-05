import OMAStatements.S_oeis_a182892
import Mathlib

open OMA.S_oeis_a182892 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a182892.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 2*X - X^2 - 2*X^3 + X^4 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (2 + 2*X - 36*X^2 + 20*X^3 + 20*X^4 + 104*X^5 + 26*X^6 + 26*X^7 - 20*X^8)*(X*d⁄dX ℚ G) + (-2*X - 8*X^2 + 10*X^3 + 14*X^4 + 84*X^5 + 82*X^6 + 56*X^7 - 20*X^8)*G = -4*X^2 - 14*X^3 + 32*X^4 + 12*X^5 + 10*X^6 := by
    linear_combination (X + 5*X^2)*((2 - 4*X - 2*X^2 - 4*X^3 + 2*X^4)*h2 - (-2 - 2*X - 6*X^2 + 4*X^3)*hG + (S*h1 - 2*d⁄dX ℚ S*hS))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+8)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/2
