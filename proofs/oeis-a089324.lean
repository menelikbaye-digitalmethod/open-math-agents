import OMAStatements.S_oeis_a089324
import Mathlib

open OMA.S_oeis_a089324 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a089324.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 6*X^2 + X^4 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (4*X - 12*X^2 - 20*X^3 + 72*X^4 - 20*X^5 - 12*X^6 + 4*X^7)*d⁄dX ℚ G + (-12*X + 32*X^2 - 32*X^4 + 12*X^5)*G = 4*X - 16*X^2 + 16*X^4 - 4*X^5 := by
    linear_combination X*((2 - 12*X^2 + 2*X^4)*h2 - (-12*X + 4*X^3)*hG + (S*h1 - 2*d⁄dX ℚ S*hS))
  have h := congrArg (coeff (m+7)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
