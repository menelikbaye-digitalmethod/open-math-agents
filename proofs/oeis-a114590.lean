import OMAStatements.S_oeis_a114590
import Mathlib

open OMA.S_oeis_a114590 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a114590.main := by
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
  have key : (8*X - 28*X^2 - 56*X^4 - 32*X^5)*d⁄dX ℚ G + (-8*X - 72*X^2 + 96*X^3 - 16*X^4)*G = 16*X^2 - 16*X^3 := mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg (coeff 0) h : (2 - 7*X - 4*X^2 : ℚ⟦X⟧) ≠ 0) (by
    linear_combination X*((2 - 8*X + 4*X^2 - 16*X^3)*h2 - (-4 + 8*X - 40*X^2)*hG + (1 + 2*X^2)^2*(S*h1 - 2*d⁄dX ℚ S*hS)))
  have h := congrArg (coeff (m+6)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
