import OMAStatements.S_oeis_a257104
import Mathlib

open OMA.S_oeis_a257104 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a257104.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 2*X - 3*X^2 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (-4*X + 28*X^2 - 56*X^3 + 4*X^4 + 64*X^5 - 16*X^6 + 12*X^7)*d⁄dX ℚ G + (8 - 40*X + 24*X^2 + 100*X^3 - 100*X^4 + 12*X^5 + 12*X^6)*G = 8 - 36*X + 12*X^2 + 84*X^3 - 68*X^4 + 12*X^5 + 12*X^6 := mul_left_cancel₀ (pow_ne_zero 1 X_ne_zero) (by
    linear_combination ((-2*X^2 + 4*X^3 + 6*X^4)*h2 - (-4*X + 10*X^2 + 18*X^3)*hG + (-X^2)^2*(S*h1 - 2*d⁄dX ℚ S*hS)))
  have h := congrArg (coeff (m+7)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
