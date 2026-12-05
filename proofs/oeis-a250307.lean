import OMAStatements.S_oeis_a250307
import Mathlib

open OMA.S_oeis_a250307 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a250307.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 8*X + 4*X^2 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (8 - 108*X + 448*X^2 - 688*X^3 + 256*X^4)*(X*d⁄dX ℚ G) + (-12*X + 272*X^2 - 768*X^3 + 256*X^4)*G = 12*X + 72*X^2 := by
    linear_combination -X*((-2 + 16*X - 8*X^2)*h2 - (8 - 8*X)*hG + (-1)^2*(S*h1 - 2*d⁄dX ℚ S*hS))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+4)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/4
