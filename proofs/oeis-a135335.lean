import OMAStatements.S_oeis_a135335
import Mathlib

open OMA.S_oeis_a135335 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a135335.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 4*X := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (4 - 28*X + 64*X^2 - 72*X^3 + 36*X^4 - 16*X^5)*(X*d⁄dX ℚ G) + (-4*X + 56*X^2 - 120*X^3 + 96*X^4 - 56*X^5)*G = 40*X^2 - 60*X^3 + 40*X^4 := by
    linear_combination -X*((-2 + 8*X)*h2 - (4)*hG + (-1)^2*(S*h1 - 2*d⁄dX ℚ S*hS))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+5)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/4
