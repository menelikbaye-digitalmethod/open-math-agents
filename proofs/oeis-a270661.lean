import OMAStatements.S_oeis_a270661
import Mathlib

open OMA.S_oeis_a270661 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270661.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 6*X + X^2 + 4*X^3 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (4*X - 16*X^2 - 52*X^3 + 64*X^4 + 76*X^5 - 64*X^6 - 28*X^7 + 16*X^8)*d⁄dX ℚ G + (80*X^2 - 8*X^3 - 48*X^4 - 16*X^5 - 8*X^7)*G = 4*X + 24*X^2 + 36*X^3 - 16*X^4 - 36*X^5 + 24*X^6 - 4*X^7 := mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg (coeff 0) h : (1 - X : ℚ⟦X⟧) ≠ 0) (by
    linear_combination -X*((-2 + 8*X + 24*X^2 - 24*X^3 - 14*X^4 + 8*X^5)*h2 - (2 + 38*X - 50*X^2 - 34*X^3 + 28*X^4)*hG + (-1 - 2*X + X^2)^2*(S*h1 - 2*d⁄dX ℚ S*hS)))
  have h := congrArg (coeff (m+8)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
